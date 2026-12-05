module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Papers.arxiv_2510_26410.LocalTuranDegree
public import Papers.arxiv_2510_26410.MainSpectralTuran

import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Wilf Theorems and Adak–Chandran Theorem (`arXiv:2510.26410`)

Formalizes the vertex-degree localized spectral Turán bound, the localized Wilf theorem, and the
Adak–Chandran localized Turán theorem (with all equality characterizations) from Liu and Ning,
*A new spectral Turán theorem for weighted graphs and consequences* (`arXiv:2510.26410`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_26410.coro_spectral_vertex_degree_localized_le`,
  `Papers.arxiv_2510_26410.coro_spectral_vertex_degree_localized_eq_iff`: vertex-degree
  localized spectral Turán inequality and equality characterization
  (`coro:spectral-vertex-degree-localized`).
- `Papers.arxiv_2510_26410.thm_spectral_localized_turan_vertex_le`,
  `Papers.arxiv_2510_26410.thm_spectral_localized_turan_vertex_eq_iff`: localized Wilf
  inequality and equality characterization (`thm:spectral-localized-Turan-vertex` /
  `coro:spectral-localized-Turan-vertex`).
- `Papers.arxiv_2510_26410.thm_ac_le`, `Papers.arxiv_2510_26410.thm_ac_eq_iff`:
  Adak–Chandran localized Turán inequality and equality characterization (`thm:AC`).

## Source correspondence

Corresponds to `coro:spectral-vertex-degree-localized` (Corollary 2.6),
`thm:spectral-localized-Turan-vertex` (Theorem 1.4), `coro:spectral-localized-Turan-vertex`
(Corollary 2.7), and `thm:AC` (Corollary 2.2) in Sections 1, 2, and 4 of `arXiv:2510.26410`.
Note that `thm:spectral-localized-Turan-vertex` (Theorem 1.4) and
`coro:spectral-localized-Turan-vertex` (Corollary 2.7) state the identical localized Wilf
inequality and equality characterization in Sections 1 and 2 of the paper.

## Formalization Notes

The equality characterization of Corollary 2.6 (`coro:spectral-vertex-degree-localized`) omits the
non-edgeless assumption `G.edgeFinset.Nonempty`: for edgeless graphs `G = ⊥`, equality `0 = 0`
holds trivially, whereas `G.cliqueNum ≤ 1`. `coro_spectral_vertex_degree_localized_eq_iff` adds
`G.edgeFinset.Nonempty`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix

section Helpers

private lemma two_mul_sum_edgeCliqueFactor_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e ≤
      ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v := by
  rw [← sum_edgeFinset_lift_add G (fun v ↦ vertexCliqueFactor G v), Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu := edgeCliqueFactor_le_vertexCliqueFactor hadj
    have hv := edgeCliqueFactor_le_vertexCliqueFactor hadj.symm
    rw [Sym2.eq_swap] at hv
    simp only [Sym2.lift_mk]
    linarith

private lemma two_mul_sum_edgeCliqueFactor_eq_of_isCompleteMultipartiteOn_support {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    {P : Fin r → Finset V} (hP : IsCompleteMultipartiteOn G G.support P) :
    2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e =
      ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v := by
  have hcl := localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr hP
  rw [← sum_edgeFinset_lift_add G (fun v ↦ vertexCliqueFactor G v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have he_cl := hcl.2 u v hadj
    have hu_cl := hcl.1 u hadj.mem_support_left
    have hv_cl := hcl.1 v hadj.mem_support_right
    simp only [Sym2.lift_mk, edgeCliqueFactor_def, vertexCliqueFactor_def, he_cl, hu_cl, hv_cl]
    ring

private lemma isCompleteMultipartite_induce_of_isRegular {V : Type*} (G : SimpleGraph V)
    (hreg : IsRegularCompleteMultipartite (G.induce G.support)) :
    (G.induce G.support).IsCompleteMultipartite := by
  rcases hreg with ⟨r, t, _, _, ⟨e⟩⟩
  exact (SimpleGraph.Iso.isCompleteMultipartite_iff
    (e.trans SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph)).mpr
      (SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _)

private lemma edgeFinset_nonempty_of_isRegularCompleteMultipartite_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : IsRegularCompleteMultipartite (G.induce G.support)) :
    G.edgeFinset.Nonempty := by
  rcases hreg with ⟨r, t, hr, ht, ⟨e⟩⟩
  let u := e.symm (⟨0, by omega⟩, ⟨0, ht⟩)
  let v := e.symm (⟨1, by omega⟩, ⟨0, ht⟩)
  have hadj_ce : (SimpleGraph.completeEquipartiteGraph r t).Adj
      (⟨0, by omega⟩, ⟨0, ht⟩) (⟨1, by omega⟩, ⟨0, ht⟩) := by
    simp [Fin.ext_iff]
  have hadj_ind : (G.induce G.support).Adj u v := e.symm.map_rel_iff.mpr hadj_ce
  exact ⟨s(u.1, v.1), G.mem_edgeFinset.mpr hadj_ind⟩

private lemma card_edgeFinset_and_sum_vertexCliqueFactor_of_iso_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (e : G.induce G.support ≃g SimpleGraph.completeEquipartiteGraph r t) :
    2 * (#G.edgeFinset : ℝ) =
        ((Finset.univ.filter (fun v : V ↦ G.degree v ≠ 0)).card : ℝ) *
          (((r - 1) * t : ℕ) : ℝ) ∧
      ∑ v : V, vertexCliqueFactor G v = (((r - 1) * t : ℕ) : ℝ) := by
  classical
  have hsupp_iff : ∀ v : V, v ∈ G.support ↔ G.degree v ≠ 0 := fun v ↦ by
    rw [SimpleGraph.mem_support, ← G.degree_pos_iff_exists_adj v, Nat.pos_iff_ne_zero]
  let S : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v ≠ 0)
  have hS_mem : ∀ v : V, v ∈ S ↔ v ∈ G.support := fun v ↦ by
    simp [S, hsupp_iff]
  have hdeg_supp : ∀ v (hv : v ∈ G.support), G.degree v = (r - 1) * t := fun v hv ↦ by
    have hd1 : G.degree v = (G.induce G.support).degree ⟨v, hv⟩ :=
      (G.degree_induce_support ⟨v, hv⟩).symm
    have hd2 : (G.induce G.support).degree ⟨v, hv⟩ =
        (SimpleGraph.completeEquipartiteGraph r t).degree (e ⟨v, hv⟩) := by
      convert (e.degree_eq ⟨v, hv⟩).symm
    rw [hd1, hd2, SimpleGraph.degree_completeEquipartiteGraph]
  have hdeg_off : ∀ v : V, v ∉ S → G.degree v = 0 := fun v hv ↦ by
    simpa [S] using hv
  have h2m : 2 * #G.edgeFinset = #S * ((r - 1) * t) := by
    rw [← G.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ hdeg_off v hv]
    have hcongr : ∑ v ∈ S, G.degree v = ∑ _ ∈ S, (r - 1) * t :=
      Finset.sum_congr rfl fun v hv ↦ hdeg_supp v ((hS_mem v).mp hv)
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have h2m_real : 2 * (#G.edgeFinset : ℝ) = (#S : ℝ) * (((r - 1) * t : ℕ) : ℝ) := by
    exact_mod_cast h2m
  have hreg_ind : IsRegularCompleteMultipartite (G.induce G.support) := ⟨r, t, hr, ht, ⟨e⟩⟩
  have hquad := (thm_local_turan_degree_eq_iff G).mpr (Or.inr hreg_ind)
  have hdeg_factor :
      ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v =
        (((r - 1) * t : ℕ) : ℝ) * ∑ v : V, vertexCliqueFactor G v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ G.support
    · rw [hdeg_supp v hv]
    · have hd0 : G.degree v = 0 := hdeg_off v (by simpa [hS_mem] using hv)
      have hfac0 : vertexCliqueFactor G v = 0 :=
        (vertexCliqueFactor_eq_zero_iff_degree_eq_zero G v).mpr hd0
      rw [hd0, hfac0, Nat.cast_zero, zero_mul, mul_zero]
  have hS_pos : 0 < ∑ v : V, vertexCliqueFactor G v := by
    let u₀ : G.support := e.symm (⟨0, by omega⟩, ⟨0, ht⟩)
    let v₀ : G.support := e.symm (⟨1, by omega⟩, ⟨0, ht⟩)
    have hadj_ce : (SimpleGraph.completeEquipartiteGraph r t).Adj
        (⟨0, by omega⟩, ⟨0, ht⟩) (⟨1, by omega⟩, ⟨0, ht⟩) := by
      simp [Fin.ext_iff]
    have hadj : G.Adj u₀.1 v₀.1 := e.symm.map_rel_iff.mpr hadj_ce
    exact lt_of_lt_of_le (vertexCliqueFactor_pos_of_adj hadj)
      (Finset.single_le_sum (fun v _ ↦ vertexCliqueFactor_nonneg G v) (Finset.mem_univ u₀.1))
  have hsum_eq : ∑ v : V, vertexCliqueFactor G v = (((r - 1) * t : ℕ) : ℝ) := by
    have hmul : (((r - 1) * t : ℕ) : ℝ) * (∑ v : V, vertexCliqueFactor G v) =
        (∑ v : V, vertexCliqueFactor G v) * (∑ v : V, vertexCliqueFactor G v) := by
      rw [← hdeg_factor, hquad, sq]
    exact (mul_right_cancel₀ hS_pos.ne' hmul).symm
  exact ⟨h2m_real, hsum_eq⟩

end Helpers

/-! ### 1. Vertex-Degree Localized Spectral Turán Bound (`coro:spectral-vertex-degree-localized`) -/

section SpectralVertexDegreeLocalized

/-- **Vertex-degree localized spectral Turán inequality (`coro:spectral-vertex-degree-localized`)**:
for every finite simple graph `G`,
`G.adjSpectralRadius ≤ √(∑ v, d(v) * (cl(v) - 1) / cl(v))`. -/
theorem coro_spectral_vertex_degree_localized_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) :=
  (coro_liu_ning_26_le G).trans (Real.sqrt_le_sqrt (two_mul_sum_edgeCliqueFactor_le G))

/-- **Equality characterization for `coro:spectral-vertex-degree-localized`**: for a finite simple
graph `G` with at least one edge, `G.adjSpectralRadius = √(∑ v, d(v) * (cl(v) - 1) / cl(v))`
if and only if `G[supp(G)]` is complete bipartite (with `ω(G) = 2`) or regular complete
multipartite (with `ω(G) ≥ 3`). -/
theorem coro_spectral_vertex_degree_localized_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    G.adjSpectralRadius = Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) ↔
      (G.cliqueNum = 2 ∧ (G.induce G.support).IsCompleteBipartite) ∨
        (3 ≤ G.cliqueNum ∧ IsRegularCompleteMultipartite (G.induce G.support)) := by
  constructor
  · intro heq
    have h1 : G.adjSpectralRadius ≤ Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e) :=
      coro_liu_ning_26_le G
    have h2 : Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e) ≤
        Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) :=
      Real.sqrt_le_sqrt (two_mul_sum_edgeCliqueFactor_le G)
    rw [← heq] at h2
    exact (coro_liu_ning_26_eq_iff G hE).mp (le_antisymm h1 h2)
  · intro hdisj
    have hrad := (coro_liu_ning_26_eq_iff G hE).mpr hdisj
    have hsum_eq :
        2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e =
          ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v := by
      rcases hdisj with ⟨_, hbip⟩ | ⟨_, hreg⟩
      · obtain ⟨P, hP⟩ :=
          (isCompleteMultipartiteOn_two_iff_isCompleteBipartite G G.support).mpr hbip
        exact two_mul_sum_edgeCliqueFactor_eq_of_isCompleteMultipartiteOn_support G (by omega) hP
      · have hcm := isCompleteMultipartite_induce_of_isRegular G hreg
        obtain ⟨h2, P, hP⟩ := exists_isCompleteMultipartiteOn_support_of_induce hE hcm
        exact two_mul_sum_edgeCliqueFactor_eq_of_isCompleteMultipartiteOn_support G h2 hP
    rw [hrad, hsum_eq]

end SpectralVertexDegreeLocalized

/-! ### 2. Localized Wilf Theorem (`thm:spectral-localized-Turan-vertex`) -/

section LocalizedWilf

/-- **Localized Wilf inequality (`thm:spectral-localized-Turan-vertex` /
`coro:spectral-localized-Turan-vertex`)**: for every finite simple graph `G`,
`G.adjSpectralRadius ≤ ∑ v, (cl(v) - 1) / cl(v)`. -/
theorem thm_spectral_localized_turan_vertex_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ ∑ v : V, vertexCliqueFactor G v := by
  have hsum_nn : 0 ≤ ∑ v : V, vertexCliqueFactor G v :=
    Finset.sum_nonneg fun v _ ↦ vertexCliqueFactor_nonneg G v
  calc
    G.adjSpectralRadius ≤ Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) :=
      coro_spectral_vertex_degree_localized_le G
    _ ≤ Real.sqrt ((∑ v : V, vertexCliqueFactor G v) ^ 2) :=
      Real.sqrt_le_sqrt (thm_local_turan_degree_le G)
    _ = ∑ v : V, vertexCliqueFactor G v := Real.sqrt_sq hsum_nn

/-- **Equality characterization for the localized Wilf theorem
(`thm:spectral-localized-Turan-vertex` / `coro:spectral-localized-Turan-vertex`)**:
`G.adjSpectralRadius = ∑ v, (cl(v) - 1) / cl(v)` if and only if `G = ⊥` or `G.induce G.support`
is a regular complete multipartite graph. -/
theorem thm_spectral_localized_turan_vertex_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius = ∑ v : V, vertexCliqueFactor G v ↔
      G = ⊥ ∨ IsRegularCompleteMultipartite (G.induce G.support) := by
  have hsum_nn : 0 ≤ ∑ v : V, vertexCliqueFactor G v :=
    Finset.sum_nonneg fun v _ ↦ vertexCliqueFactor_nonneg G v
  have hdeg_nn : 0 ≤ ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (vertexCliqueFactor_nonneg G v)
  constructor
  · intro heq
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      have h1 : G.adjSpectralRadius ≤
          Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) :=
        coro_spectral_vertex_degree_localized_le G
      have h2 : Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) ≤
          ∑ v : V, vertexCliqueFactor G v := by
        calc
          Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v)
              ≤ Real.sqrt ((∑ v : V, vertexCliqueFactor G v) ^ 2) :=
            Real.sqrt_le_sqrt (thm_local_turan_degree_le G)
          _ = ∑ v : V, vertexCliqueFactor G v := Real.sqrt_sq hsum_nn
      have hsqrt_eq : Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) =
          ∑ v : V, vertexCliqueFactor G v := le_antisymm h2 (heq ▸ h1)
      have hsq_eq : ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v =
          (∑ v : V, vertexCliqueFactor G v) ^ 2 := by
        have := congrArg (· ^ 2) hsqrt_eq
        rwa [Real.sq_sqrt hdeg_nn] at this
      exact ((thm_local_turan_degree_eq_iff G).mp hsq_eq).resolve_left hbot
  · rintro (rfl | hreg)
    · have hx0 : ∀ v : V, vertexCliqueFactor (⊥ : SimpleGraph V) v = 0 := fun v ↦
        (vertexCliqueFactor_eq_zero_iff_degree_eq_zero ⊥ v).mpr (by simp)
      rw [SimpleGraph.adjSpectralRadius_bot, Finset.sum_eq_zero fun v _ ↦ hx0 v]
    · have hE := edgeFinset_nonempty_of_isRegularCompleteMultipartite_induce hreg
      have hcm := isCompleteMultipartite_induce_of_isRegular G hreg
      obtain ⟨h2, P, hP⟩ := exists_isCompleteMultipartiteOn_support_of_induce hE hcm
      have hrad : G.adjSpectralRadius =
          Real.sqrt (∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v) := by
        rw [coro_spectral_vertex_degree_localized_eq_iff G hE]
        rcases Nat.eq_or_lt_of_le h2 with hω2 | hω3
        · refine Or.inl ⟨hω2.symm, ?_⟩
          let P2 : Fin 2 → Finset V := fun i ↦ P (finCongr hω2 i)
          have hP2 : IsCompleteMultipartiteOn G G.support P2 := by
            refine ⟨fun i ↦ hP.1 _, fun i j hij ↦ hP.2.1 ((finCongr hω2).injective.ne hij),
              ?_, fun i ↦ hP.2.2.2.1 _,
              fun i j hij ↦ hP.2.2.2.2 ((finCongr hω2).injective.ne hij)⟩
            ext v
            simp only [Set.mem_iUnion, Finset.mem_coe, P2]
            rw [← hP.2.2.1, Set.mem_iUnion]
            exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦
              ⟨(finCongr hω2).symm j, by simpa using hj⟩⟩
          exact (isCompleteMultipartiteOn_two_iff_isCompleteBipartite G G.support).mp ⟨P2, hP2⟩
        · exact Or.inr ⟨hω3, hreg⟩
      have hdeg_eq := (thm_local_turan_degree_eq_iff G).mpr (Or.inr hreg)
      rw [hrad, hdeg_eq, Real.sqrt_sq hsum_nn]

end LocalizedWilf

/-! ### 3. Adak–Chandran Localized Turán Theorem (`thm:AC`) -/

section AdakChandran

/-- **Adak–Chandran localized Turán inequality (`thm:AC`)**: for every finite simple graph `G`
on `n` vertices and `m` edges, `m ≤ (n / 2) * ∑ v, (cl(v) - 1) / cl(v)`. -/
theorem thm_ac_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) ≤ ((Fintype.card V : ℝ) / 2) * ∑ v : V, vertexCliqueFactor G v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hm0 : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with | _ u _ => exact IsEmpty.elim hV u
    simp [hm0]
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have havg : (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) ≤
        ∑ v : V, vertexCliqueFactor G v := by
      have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc
        (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)
            = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by rw [hdeg_sum]
        _ ≤ G.adjSpectralRadius := G.avgDegree_le_adjSpectralRadius
        _ ≤ ∑ v : V, vertexCliqueFactor G v := thm_spectral_localized_turan_vertex_le G
    have hmul := (div_le_iff₀ hn_pos).mp havg
    linarith

/-- **Equality characterization for the Adak–Chandran theorem (`thm:AC`)**: equality holds in
`m ≤ (n / 2) * ∑ v, (cl(v) - 1) / cl(v)` if and only if `G = ⊥` or `G` is a regular complete
multipartite graph. -/
theorem thm_ac_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) = ((Fintype.card V : ℝ) / 2) * ∑ v : V, vertexCliqueFactor G v ↔
      G = ⊥ ∨ IsRegularCompleteMultipartite G := by
  constructor
  · intro heq
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      have hadj : ∃ u v : V, G.Adj u v := by
        by_contra hnone
        push Not at hnone
        exact hbot (SimpleGraph.ext (funext₂ fun u v ↦
          propext ⟨fun h ↦ absurd h (hnone u v), False.elim⟩))
      obtain ⟨u₀, _⟩ := hadj
      have : Nonempty V := ⟨u₀⟩
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      have havg_eq :
          (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) =
            ∑ v : V, vertexCliqueFactor G v := by
        rw [hdeg_sum, div_eq_iff hn_pos.ne']
        linarith
      have hrad_eq : G.adjSpectralRadius = ∑ v : V, vertexCliqueFactor G v :=
        le_antisymm (thm_spectral_localized_turan_vertex_le G)
          (havg_eq ▸ G.avgDegree_le_adjSpectralRadius)
      have hreg_ind : IsRegularCompleteMultipartite (G.induce G.support) :=
        ((thm_spectral_localized_turan_vertex_eq_iff G).mp hrad_eq).resolve_left hbot
      rcases hreg_ind with ⟨r, t, hr, ht, ⟨e⟩⟩
      obtain ⟨h2m_real, hsum_eq⟩ :=
        card_edgeFinset_and_sum_vertexCliqueFactor_of_iso_induce G hr ht e
      let S : Finset V := Finset.univ.filter (fun v : V ↦ G.degree v ≠ 0)
      have hrt_pos : (0 : ℝ) < (((r - 1) * t : ℕ) : ℝ) := by
        have hpos : 0 < (r - 1) * t := Nat.mul_pos (by omega) ht
        exact_mod_cast hpos
      have hn_eq_S_real : (Fintype.card V : ℝ) = (S.card : ℝ) := by
        have h2m_lhs : 2 * (#G.edgeFinset : ℝ) =
            (Fintype.card V : ℝ) * (((r - 1) * t : ℕ) : ℝ) := by
          rw [← hsum_eq]
          linarith
        exact mul_right_cancel₀ hrt_pos.ne' (h2m_lhs.symm.trans h2m_real)
      have hn_eq_S : Fintype.card V = S.card := Nat.cast_injective hn_eq_S_real
      have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S hn_eq_S.symm
      have hsupp_all : ∀ v : V, v ∈ G.support := fun v ↦ by
        have hvS : v ∈ S := hS_univ ▸ Finset.mem_univ v
        have hd : G.degree v ≠ 0 := (Finset.mem_filter.mp hvS).2
        rw [SimpleGraph.mem_support, ← G.degree_pos_iff_exists_adj v]
        exact Nat.pos_of_ne_zero hd
      let iso_ind : G ≃g G.induce G.support :=
        { toFun := fun v ↦ ⟨v, hsupp_all v⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact ⟨r, t, hr, ht, ⟨iso_ind.trans e⟩⟩
  · rintro (rfl | hreg)
    · have hx0 : ∀ v : V, vertexCliqueFactor (⊥ : SimpleGraph V) v = 0 := fun v ↦
        (vertexCliqueFactor_eq_zero_iff_degree_eq_zero ⊥ v).mpr (by simp)
      simp [hx0]
    · rcases hreg with ⟨r, t, hr, ht, ⟨e⟩⟩
      have hdeg_all : ∀ v : V, G.degree v = (r - 1) * t := fun v ↦ by
        have hd := e.degree_eq v
        rw [SimpleGraph.degree_completeEquipartiteGraph] at hd
        exact hd.symm
      have hsupp_all : ∀ v : V, v ∈ G.support := fun v ↦ by
        rw [SimpleGraph.mem_support, ← G.degree_pos_iff_exists_adj v, hdeg_all v]
        exact Nat.mul_pos (by omega) ht
      let iso_ind : G.induce G.support ≃g G :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, hsupp_all v⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      obtain ⟨h2m_real, hsum_eq⟩ :=
        card_edgeFinset_and_sum_vertexCliqueFactor_of_iso_induce G hr ht (iso_ind.trans e)
      have hS_univ : Finset.univ.filter (fun v : V ↦ G.degree v ≠ 0) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro v _
        rw [hdeg_all v]
        exact (Nat.mul_pos (by omega) ht).ne'
      rw [hS_univ, Finset.card_univ] at h2m_real
      rw [hsum_eq]
      linarith

end AdakChandran

end Papers.arxiv_2510_26410
