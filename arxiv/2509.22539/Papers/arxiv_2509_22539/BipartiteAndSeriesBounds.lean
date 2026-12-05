module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2509_22539.Defs
public import Papers.arxiv_2509_22539.LowerBounds
public import Papers.arxiv_2509_22539.UpperBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Papers.arxiv_2509_22539.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Total Randić Energy, Bipartite Equidistribution, and Binomial Series Bounds

This module formalizes Corollary 3.3, Lemma 3.1, Corollary 3.4, Lemma 3.2, and Propositions
3.1–3.2 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a
vertex"* (`arXiv:2509.22539v1`), Section 3 (lines 294–396):

1. **General Randić index and total Randić energy bounds (Corollary 3.3)**:
   $2 R^{(-1)}(G) \le \mathcal{RE}(G) \le \sum_{u \in V} \sqrt{(R^2)_{uu}}$, using canonical
   `SimpleGraph.generalRandicIndex` from `PaperLib.Combinatorics.TopologicalIndex.Randic`,
   with lower equality iff $G \cong K_{n_1, n_2}$, corrected upper equality iff $|V(G)| = 2$,
   and the counterexample $S_3$ to the source's upper-equality characterization
   (`starThree_counterexample_cor33`).
2. **Bipartite partition equidistribution and two-sided bounds (Lemma 3.1 & Corollary 3.4)**:
   equal distribution $\sum_{v \in V_1} \mathcal{RE}_G(v) = \sum_{v \in V_2} \mathcal{RE}_G(v) =
   \frac{1}{2}\mathcal{RE}(G)$ (`sum_randicVertexEnergy_bipartite_eq_half`) and two-sided
   bounds for $\frac{1}{2}\mathcal{RE}(G)$ (`bipartite_half_randicEnergy_bounds`).
3. **Binomial power series expansion and truncated upper bounds (Lemma 3.2 & Propositions
   3.1–3.2)**: convergent binomial expansion $\mathcal{RE}_G(v) = \sum_{k=0}^\infty
   \binom{1/2}{k}((R(G)^2 - I)^k)_{vv}$ (`randicVertexEnergy_hasSum_binomial`,
   `randicVertexEnergy_eq_tsum_binomial`), together with the linear and quadratic truncated
   upper bounds (`randicVertexEnergy_le_half_sq_diag_add_one`,
   `randicVertexEnergy_le_three_eighths_bound`).

## Main declarations

- `two_mul_generalRandicIndex_neg_one`, `two_mul_generalRandicIndex_neg_one_le_randicEnergy`,
  `randicEnergy_le_sum_sqrt_sq_diag`, `two_mul_generalRandicIndex_neg_one_eq_randicEnergy_iff`,
  `randicEnergy_eq_sum_sqrt_sq_diag_iff`, `starThree_counterexample_cor33` (Corollary 3.3).
- `sum_randicVertexEnergy_bipartite_eq_half` (Lemma 3.1).
- `bipartite_half_randicEnergy_bounds` (Corollary 3.4).
- `randicVertexEnergy_hasSum_binomial`, `randicVertexEnergy_eq_tsum_binomial` (Lemma 3.2).
- `randicVertexEnergy_le_half_sq_diag_add_one` (Proposition 3.1).
- `randicVertexEnergy_le_three_eighths_bound` (Proposition 3.2).

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 3, Corollary 3.3, Lemma 3.1, Corollary 3.4, Lemma 3.2, and
Propositions 3.1–3.2 (lines 294–396).

## Formalization Notes

See `README.md#formalization-notes` regarding Corollary 3.3: for connected graphs on $n \ge 2$
vertices, equality $\mathcal{RE}(G) = \sum_{u \in V} \sqrt{(R^2)_{uu}}$ holds if and only if
$|V(G)| = 2$ (`randicEnergy_eq_sum_sqrt_sq_diag_iff`), and fails on $S_3$
(`starThree_counterexample_cor33`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

section SpectralHelpers

variable {V : Type*} [Fintype V]

private noncomputable def eigMat [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ := (isHermitian_randicMatrix G).eigenvectorUnitary

private noncomputable def eigVal [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    V → ℝ := (isHermitian_randicMatrix G).eigenvalues

private lemma eigMat_mul_transpose [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    eigMat G * (eigMat G)ᵀ = 1 := by
  simpa [eigMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self (isHermitian_randicMatrix G).eigenvectorUnitary

private lemma eigMat_transpose_mul [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (eigMat G)ᵀ * eigMat G = 1 := mul_eq_one_comm.mp (eigMat_mul_transpose G)

private lemma randicMatrix_eq_eigMat [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix G = eigMat G * Matrix.diagonal (eigVal G) * (eigMat G)ᵀ := by
  simpa [eigMat, eigVal, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_randicMatrix G).spectral_theorem

private lemma randicMatrix_mulVec_eigMat [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u j : V) :
    ∑ v : V, randicMatrix G u v * eigMat G v j = eigVal G j * eigMat G u j := by
  have h := congrFun ((isHermitian_randicMatrix G).mulVec_eigenvectorBasis j) u
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h; exact h

private lemma eigMat_row_sq_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ j : V, eigMat G v j ^ 2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrFun (congrFun (eigMat_mul_transpose G) v) v

private lemma eigMat_col_sq_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ∑ v : V, eigMat G v j ^ 2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrFun (congrFun (eigMat_transpose_mul G) j) j

private lemma randicVertexEnergy_eq_sum_eigMat [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v = ∑ j : V, eigMat G v j ^ 2 * |eigVal G j| :=
  randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v

private lemma randicMatrix_pow_diag_eq_sum_eigMat [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (v : V) :
    ((randicMatrix G) ^ k) v v = ∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ k :=
  randicMatrix_pow_diag_eq_sum_sq_mul_pow G
    (eigMat_mul_transpose G) (randicMatrix_eq_eigMat G) k v

private lemma eigVal_eq_randicEigenvalues [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : V) :
    eigVal G j =
      randicEigenvalues G
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm j) := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  rw [randicEigenvalues_eq_eigenvalues₀,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, Equiv.apply_symm_apply]
  rfl

private lemma abs_eigVal_le_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    |eigVal G j| ≤ 1 := by
  rw [eigVal_eq_randicEigenvalues]; exact abs_randicEigenvalues_le_one G _

private lemma eigVal_sq_le_abs [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    eigVal G j ^ 2 ≤ |eigVal G j| := by
  calc
    eigVal G j ^ 2 = |eigVal G j| * |eigVal G j| := by rw [← sq_abs, sq]
    _ ≤ |eigVal G j| * 1 := mul_le_mul_of_nonneg_left (abs_eigVal_le_one G j) (abs_nonneg _)
    _ = |eigVal G j| := mul_one _

private lemma eq_or_eq_of_card_le_two (hcard : Fintype.card V ≤ 2) {a b : V} (hab : a ≠ b)
    (z : V) : z = a ∨ z = b := by
  classical
  by_contra hne; push Not at hne
  have h3 : ({a, b, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne.2.symm]
    · simp [hab, hne.1.symm]
  have hle := Finset.card_le_card (Finset.subset_univ ({a, b, z} : Finset V))
  rw [Finset.card_univ] at hle; omega

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

end SpectralHelpers

/-! ### 1. General Randić Index and Total Randić Energy Bounds (Corollary 3.3) -/

section Corollary33

variable {V : Type*} [Fintype V]

/-- Handshake expansion of $2 R^{(-1)}(G)$ as the trace of $R(G)^2$. -/
theorem two_mul_generalRandicIndex_neg_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.generalRandicIndex (-1) =
      ∑ u : V, (1 / (G.degree u : ℝ)) * ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ)) := by
  rw [SimpleGraph.generalRandicIndex_eq_degreeTopologicalIndex,
    SimpleGraph.degreeTopologicalIndex_def]
  have hhalf :
      2 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v then ((G.degree u : ℝ) * G.degree v) ^ (-1 : ℝ) else 0) =
      ∑ u : V, ∑ v : V,
        if G.Adj u v then ((G.degree u : ℝ) * G.degree v) ^ (-1 : ℝ) else 0 := by ring
  rw [hhalf]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [Real.rpow_neg_one, mul_inv, one_div, one_div]

/-- Global Randić energy lower bound: $2 R^{(-1)}(G) \le \mathcal{RE}(G)$. -/
theorem two_mul_generalRandicIndex_neg_one_le_randicEnergy [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.generalRandicIndex (-1) ≤ randicEnergy G := by
  rw [two_mul_generalRandicIndex_neg_one, ← sum_randicVertexEnergy_eq_randicEnergy]
  exact Finset.sum_le_sum fun v _ ↦ randicVertexEnergy_ge_sq_diag G v

/-- Global Randić energy upper bound:
$\mathcal{RE}(G) \le \sum_{u \in V} \sqrt{\frac{1}{d_u} \sum_{v \sim u} \frac{1}{d_v}}$. -/
theorem randicEnergy_le_sum_sqrt_sq_diag [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randicEnergy G ≤
      ∑ u : V,
        Real.sqrt
          ((1 / (G.degree u : ℝ)) * ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ))) := by
  rw [← sum_randicVertexEnergy_eq_randicEnergy]
  exact Finset.sum_le_sum fun u _ ↦ randicVertexEnergy_le_sqrt_sq_diag G u

/-- Lower equality characterization for total Randić energy: on a connected graph `G` with
$n \ge 2$ vertices, $2 R^{(-1)}(G) = \mathcal{RE}(G)$ iff $G \cong K_{n_1, n_2}$. -/
theorem two_mul_generalRandicIndex_neg_one_eq_randicEnergy_iff [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 * G.generalRandicIndex (-1) = randicEnergy G ↔
      ∃ (n₁ n₂ : ℕ), 1 ≤ n₁ ∧ 1 ≤ n₂ ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)) := by
  rw [two_mul_generalRandicIndex_neg_one, ← sum_randicVertexEnergy_eq_randicEnergy,
    Finset.sum_eq_sum_iff_of_le (fun v _ ↦ randicVertexEnergy_ge_sq_diag G v),
    ← randicVertexEnergy_eq_sq_diag_iff hconn hcard]
  exact ⟨fun h v ↦ (h v (Finset.mem_univ v)).symm, fun h v _ ↦ (h v).symm⟩

/-- Upper equality characterization for total Randić energy: on a connected graph `G` with
$n \ge 2$ vertices, $\mathcal{RE}(G) = \sum_{u \in V} \sqrt{(R^2)_{uu}}$ iff $|V(G)| = 2$. -/
theorem randicEnergy_eq_sum_sqrt_sq_diag_iff [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    randicEnergy G =
      ∑ u : V,
        Real.sqrt ((1 / (G.degree u : ℝ)) * ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ))) ↔
    Fintype.card V = 2 := by
  rw [← sum_randicVertexEnergy_eq_randicEnergy,
    Finset.sum_eq_sum_iff_of_le (fun u _ ↦ randicVertexEnergy_le_sqrt_sq_diag G u)]
  constructor
  · intro hall; by_contra hne2
    have hlt2 : 2 < (Finset.univ : Finset V).card := by
      simpa using (by omega : 2 < Fintype.card V)
    obtain ⟨u, _, v, _, w, _, huv, huw, hvw⟩ := Finset.two_lt_card.mp hlt2
    have hGu :=
      (randicVertexEnergy_eq_sqrt_sq_diag_iff hconn hcard u).mp (hall u (Finset.mem_univ u))
    have hGv :=
      (randicVertexEnergy_eq_sqrt_sq_diag_iff hconn hcard v).mp (hall v (Finset.mem_univ v))
    have hadj_vw : G.Adj v w := by rw [hGv, SimpleGraph.starGraph_adj]; exact ⟨hvw, Or.inl rfl⟩
    rw [hGu, SimpleGraph.starGraph_adj] at hadj_vw
    rcases hadj_vw.2 with rfl | rfl
    · exact huv rfl
    · exact huw rfl
  · intro hcard2 u _
    classical
    have hstar : G = SimpleGraph.starGraph u := by
      ext a b; rw [SimpleGraph.starGraph_adj]
      refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
      · rcases eq_or_eq_of_card_le_two (by omega) hadj.ne u with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro ⟨hab, ha | hb⟩
        · subst ha; obtain ⟨p⟩ := hconn.preconnected b a
          cases p with
          | nil => exact False.elim (hab rfl)
          | @cons _ z _ hbz _ =>
            rcases eq_or_eq_of_card_le_two (by omega) hab.symm z with rfl | rfl
            · exact False.elim (hbz.ne rfl)
            · exact hbz.symm
        · subst hb; obtain ⟨p⟩ := hconn.preconnected a b
          cases p with
          | nil => exact False.elim (hab rfl)
          | @cons _ z _ haz _ =>
            rcases eq_or_eq_of_card_le_two (by omega) hab z with rfl | rfl
            · exact False.elim (haz.ne rfl)
            · exact haz
    exact (randicVertexEnergy_eq_sqrt_sq_diag_iff hconn hcard u).mpr hstar

/-- Counterexample on $S_3$ to the star-graph upper equality claim for total Randić energy:
$\mathcal{RE}(S_3) = 2 \ne 1 + \sqrt{2} = \sum_{u \in V(S_3)} \sqrt{(R^2)_{uu}}$. -/
theorem starThree_counterexample_cor33 :
    let S3 : SimpleGraph (Fin 3) := SimpleGraph.starGraph 0
    S3.Connected ∧
      randicEnergy S3 = 2 ∧
      (∑ u : Fin 3,
        Real.sqrt
          ((1 / (S3.degree u : ℝ)) * ∑ v ∈ S3.neighborFinset u, (1 / (S3.degree v : ℝ)))) =
        1 + Real.sqrt 2 ∧
      randicEnergy S3 ≠
        ∑ u : Fin 3,
          Real.sqrt ((1 / (S3.degree u : ℝ)) *
            ∑ v ∈ S3.neighborFinset u, (1 / (S3.degree v : ℝ))) := by
  intro S3
  have hnbr0 : S3.neighborFinset 0 = {1, 2} := by ext x; fin_cases x <;> simp [S3]
  have hnbr1 : S3.neighborFinset 1 = {0} := by ext x; fin_cases x <;> simp [S3]
  have hnbr2 : S3.neighborFinset 2 = {0} := by ext x; fin_cases x <;> simp [S3]
  have hd0 : (S3.degree 0 : ℝ) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr0]; norm_num
  have hd1 : (S3.degree 1 : ℝ) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr1]; norm_num
  have hd2 : (S3.degree 2 : ℝ) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr2]; norm_num
  have hsum0 :
      (1 / (S3.degree 0 : ℝ)) * ∑ v ∈ S3.neighborFinset 0, (1 / (S3.degree v : ℝ)) = 1 := by
    rw [hnbr0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hd0, hd1, hd2]; norm_num
  have hE0 : randicVertexEnergy S3 0 = 1 := by
    have heq := randicVertexEnergy_le_sqrt_sq_diag S3 0
    have hge := randicVertexEnergy_ge_sq_diag S3 0
    rw [hsum0, Real.sqrt_one] at heq; rw [hsum0] at hge; linarith
  have hE1 : randicVertexEnergy S3 1 = 1 / 2 := by
    have h := randicVertexEnergy_starGraph_leaf_eq_min (by omega : 2 ≤ 3) 1 (by decide)
    change randicVertexEnergy S3 1 = 1 / ((3 : ℝ) - 1) at h; rw [h]; norm_num
  have hE2 : randicVertexEnergy S3 2 = 1 / 2 := by
    have h := randicVertexEnergy_starGraph_leaf_eq_min (by omega : 2 ≤ 3) 2 (by decide)
    change randicVertexEnergy S3 2 = 1 / ((3 : ℝ) - 1) at h; rw [h]; norm_num
  have hE : randicEnergy S3 = 2 := by
    rw [← sum_randicVertexEnergy_eq_randicEnergy, Fin.sum_univ_three, hE0, hE1, hE2]; norm_num
  have hsum :
      (∑ u : Fin 3,
        Real.sqrt
          ((1 / (S3.degree u : ℝ)) * ∑ v ∈ S3.neighborFinset u, (1 / (S3.degree v : ℝ)))) =
        1 + Real.sqrt 2 := by
    rw [Fin.sum_univ_three, hsum0, Real.sqrt_one, hnbr1, hnbr2, Finset.sum_singleton,
      hd0, hd1, hd2]
    have h1 : Real.sqrt ((1 / (1 : ℝ)) * (1 / 2)) = Real.sqrt 2 / 2 := by
      rw [one_div_one, one_mul, Real.sqrt_div (by norm_num), Real.sqrt_one]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    rw [h1]; ring
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨SimpleGraph.connected_starGraph 0, hE, hsum, by rw [hE, hsum]; linarith⟩

end Corollary33

/-! ### 2. Bipartite Partition Equidistribution and Two-Sided Bounds
(Lemma 3.1 & Corollary 3.4) -/

section Lemma31AndCorollary34

variable {V : Type*} [Fintype V]

/-- Bipartite partition equidistribution:
$\sum_{c(v) = 0} \mathcal{RE}_G(v) = \sum_{c(v) = 1} \mathcal{RE}_G(v) =
\frac{1}{2}\mathcal{RE}(G)$ for any 2-coloring `c : G.Coloring (Fin 2)`. -/
theorem sum_randicVertexEnergy_bipartite_eq_half [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ c v = 0), randicVertexEnergy G v) =
      (1 / 2 : ℝ) * randicEnergy G ∧
    (∑ v ∈ Finset.univ.filter (fun v ↦ c v = 1), randicVertexEnergy G v) =
      (1 / 2 : ℝ) * randicEnergy G := by
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs_adj : ∀ {u v : V}, G.Adj u v → s u * s v = -1 := by
    intro u v hadj
    rcases fin2_eq_zero_or_one (c u) with hu | hu <;>
      rcases fin2_eq_zero_or_one (c v) with hv | hv
    · exact False.elim (c.valid hadj (hu.trans hv.symm))
    · simp [s, hu, hv]
    · simp [s, hu, hv]
    · exact False.elim (c.valid hadj (hu.trans hv.symm))
  have hsym : ∀ u v : V, randicMatrix G u v = randicMatrix G v u := fun u v ↦ by
    by_cases hadj : G.Adj u v
    · rw [randicMatrix_apply_of_adj G hadj, randicMatrix_apply_of_adj G hadj.symm, mul_comm]
    · simp [randicMatrix_apply, hadj, show ¬ G.Adj v u from fun h ↦ hadj h.symm]
  have hquad_zero : ∀ j : V, eigVal G j * (∑ v : V, s v * eigMat G v j ^ 2) = 0 := by
    intro j
    have heig_s : ∀ u : V,
        ∑ v : V, randicMatrix G u v * (s v * eigMat G v j) =
          -eigVal G j * (s u * eigMat G u j) := by
      intro u
      have hneg_row :
          (∑ v : V, randicMatrix G u v * (s v * eigMat G v j)) =
            -s u * ∑ v : V, randicMatrix G u v * eigMat G v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hadj : G.Adj u v
        · have hsu2 : s u * s u = 1 := by dsimp [s]; split_ifs <;> norm_num
          calc
            randicMatrix G u v * (s v * eigMat G v j)
                = (s u * s u) * randicMatrix G u v * (s v * eigMat G v j) := by rw [hsu2, one_mul]
            _ = (s u * s v) * (s u * randicMatrix G u v * eigMat G v j) := by ring
            _ = -s u * (randicMatrix G u v * eigMat G v j) := by rw [hs_adj hadj]; ring
        · simp [randicMatrix_apply, hadj]
      rw [hneg_row, randicMatrix_mulVec_eigMat G u j]; ring
    have hlhs :
        (∑ u : V, eigMat G u j * ∑ v : V, randicMatrix G u v * (s v * eigMat G v j)) =
          eigVal G j * ∑ v : V, s v * eigMat G v j ^ 2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcol :
          (∑ u : V, eigMat G u j * (randicMatrix G u v * (s v * eigMat G v j))) =
            (∑ u : V, randicMatrix G v u * eigMat G u j) * (s v * eigMat G v j) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hsym u v]; ring
      rw [hcol, randicMatrix_mulVec_eigMat G v j]; ring
    have hrhs :
        (∑ u : V, eigMat G u j * (-eigVal G j * (s u * eigMat G u j))) =
          -eigVal G j * ∑ u : V, s u * eigMat G u j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    have heq :
        (∑ u : V, eigMat G u j * ∑ v : V, randicMatrix G u v * (s v * eigMat G v j)) =
          ∑ u : V, eigMat G u j * (-eigVal G j * (s u * eigMat G u j)) :=
      Finset.sum_congr rfl fun u _ ↦ by rw [heig_s u]
    rw [hlhs, hrhs] at heq; linarith
  have hdiff : ∑ v : V, s v * randicVertexEnergy G v = 0 := by
    simp_rw [randicVertexEnergy_eq_sum_eigMat G, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : (∑ v : V, s v * (eigMat G v j ^ 2 * |eigVal G j|)) =
        |eigVal G j| * ∑ v : V, s v * eigMat G v j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hfac]; by_cases hj : eigVal G j = 0
    · simp [hj]
    · rw [(mul_eq_zero.mp (hquad_zero j)).resolve_left hj, mul_zero]
  let V₀ := Finset.univ.filter (c · = 0); let V₁ := Finset.univ.filter (c · = 1)
  have hsplit_s :
      (∑ v : V, s v * randicVertexEnergy G v) =
        (∑ v ∈ V₀, randicVertexEnergy G v) - (∑ v ∈ V₁, randicVertexEnergy G v) := by
    have hpart : ∀ v : V, s v * randicVertexEnergy G v =
        (if c v = 0 then randicVertexEnergy G v else 0) -
          (if c v = 1 then randicVertexEnergy G v else 0) := fun v ↦ by
      rcases fin2_eq_zero_or_one (c v) with h | h <;> simp [s, h]
    simp_rw [hpart, Finset.sum_sub_distrib, ← Finset.sum_filter]; rfl
  have hsplit_tot :
      (∑ v ∈ V₀, randicVertexEnergy G v) + (∑ v ∈ V₁, randicVertexEnergy G v) =
        randicEnergy G := by
    rw [← sum_randicVertexEnergy_eq_randicEnergy]
    have hpart : ∀ v : V, randicVertexEnergy G v =
        (if c v = 0 then randicVertexEnergy G v else 0) +
          (if c v = 1 then randicVertexEnergy G v else 0) := fun v ↦ by
      rcases fin2_eq_zero_or_one (c v) with h | h <;> simp [h]
    conv_rhs => rw [Finset.sum_congr rfl fun v _ ↦ hpart v]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  constructor <;> linarith

/-- Two-sided bounds for $\frac{1}{2}\mathcal{RE}(G)$ over color class $V_1 = \{v : c(v) = 0\}$,
with equality characterizations $G \cong K_{n_1,n_2}$ (lower) and $V_1 = \{c_0\}$ with
$G = \mathrm{starGraph}(c_0)$ (upper). -/
theorem bipartite_half_randicEnergy_bounds [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) :
    let V₁ := Finset.univ.filter (fun v : V ↦ c v = 0)
    ((∑ v ∈ V₁, (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) ≤
        (1 / 2 : ℝ) * randicEnergy G) ∧
      ((1 / 2 : ℝ) * randicEnergy G ≤
        ∑ v ∈ V₁,
          Real.sqrt ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)))) ∧
      (G.Connected → 2 ≤ Fintype.card V →
        ((∑ v ∈ V₁, (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) =
            (1 / 2 : ℝ) * randicEnergy G ↔
          ∃ (n₁ n₂ : ℕ), 1 ≤ n₁ ∧ 1 ≤ n₂ ∧
            Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)))) ∧
      (G.Connected → 2 ≤ Fintype.card V →
        ((1 / 2 : ℝ) * randicEnergy G =
            ∑ v ∈ V₁,
              Real.sqrt
                ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) ↔
          ∃ c₀ : V, V₁ = {c₀} ∧ G = SimpleGraph.starGraph c₀)) := by
  intro V₁
  have hhalf := (sum_randicVertexEnergy_bipartite_eq_half G c).1
  change ∑ v ∈ V₁, randicVertexEnergy G v = (1 / 2 : ℝ) * randicEnergy G at hhalf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hhalf]; exact Finset.sum_le_sum fun v _ ↦ randicVertexEnergy_ge_sq_diag G v
  · rw [← hhalf]; exact Finset.sum_le_sum fun v _ ↦ randicVertexEnergy_le_sqrt_sq_diag G v
  · intro hconn hcard
    rw [← hhalf, Finset.sum_eq_sum_iff_of_le (fun v _ ↦ randicVertexEnergy_ge_sq_diag G v),
      ← randicVertexEnergy_eq_sq_diag_iff hconn hcard]
    refine ⟨fun hallV1 w ↦ ?_, fun hall v _ ↦ (hall v).symm⟩
    have hunit_all : ∀ j : V, |eigVal G j| = eigVal G j ^ 2 := by
      intro j
      by_cases hex : ∃ v ∈ V₁, eigMat G v j ≠ 0
      · obtain ⟨v, hv1, hvne⟩ := hex
        have hv_eq : randicVertexEnergy G v = ((randicMatrix G) ^ 2) v v := by
          rw [(hallV1 v hv1).symm, randicMatrix_sq_diag_eq G v]
        rw [randicVertexEnergy_eq_sum_eigMat G v,
          randicMatrix_pow_diag_eq_sum_eigMat G 2 v] at hv_eq
        have hsum0 : ∑ i : V, eigMat G v i ^ 2 * (|eigVal G i| - eigVal G i ^ 2) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
        have hj0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (eigVal_sq_le_abs G i))).mp
            hsum0 j (Finset.mem_univ j)
        rcases mul_eq_zero.mp hj0 with hy0 | hdiff0
        · exact False.elim (hvne (sq_eq_zero_iff.mp hy0))
        · exact sub_eq_zero.mp hdiff0
      · push Not at hex; have hcol := eigMat_col_sq_sum G j
        have hex_u : ∃ u : V, eigMat G u j ≠ 0 := by
          by_contra! hall0
          have h0 : ∑ u : V, eigMat G u j ^ 2 = 0 :=
            Finset.sum_eq_zero fun u _ ↦ by simp [hall0 u]
          linarith
        obtain ⟨u, hune⟩ := hex_u; have hmul := randicMatrix_mulVec_eigMat G u j
        have hrow0 : ∑ z : V, randicMatrix G u z * eigMat G z j = 0 := by
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hadj : G.Adj u z
          · have hcz : c z = 0 := by
              rcases fin2_eq_zero_or_one (c u) with hu0 | hu1
              · exact False.elim
                  (hune (hex u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩)))
              · rcases fin2_eq_zero_or_one (c z) with hz0 | hz1
                · exact hz0
                · exact False.elim (c.valid hadj (hu1.trans hz1.symm))
            rw [hex z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcz⟩), mul_zero]
          · simp [randicMatrix_apply, hadj]
        have hlam0 : eigVal G j = 0 :=
          (mul_eq_zero.mp (by linarith : eigVal G j * eigMat G u j = 0)).resolve_right hune
        simp [hlam0]
    rw [randicVertexEnergy_eq_sum_eigMat G w, ← randicMatrix_sq_diag_eq G w,
      randicMatrix_pow_diag_eq_sum_eigMat G 2 w]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hunit_all j]
  · intro hconn hcard
    rw [← hhalf, Finset.sum_eq_sum_iff_of_le (fun v _ ↦ randicVertexEnergy_le_sqrt_sq_diag G v)]
    constructor
    · intro hallV1
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega); obtain ⟨a⟩ := ‹Nonempty V›
      obtain ⟨b, hab⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) a
      obtain ⟨p⟩ := hconn.preconnected a b
      obtain ⟨u, w, hadj⟩ : ∃ u v : V, G.Adj u v := by
        cases p with
        | nil => exact False.elim (hab rfl)
        | @cons _ w _ hadj _ => exact ⟨a, w, hadj⟩
      obtain ⟨c₀, hc₀, _⟩ : ∃ c₀ ∈ V₁, True := by
        rcases fin2_eq_zero_or_one (c u) with hu0 | hu1
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩, trivial⟩
        · rcases fin2_eq_zero_or_one (c w) with hw0 | hw1
          · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩, trivial⟩
          · exact False.elim (c.valid hadj (hu1.trans hw1.symm))
      have hstar : G = SimpleGraph.starGraph c₀ :=
        (randicVertexEnergy_eq_sqrt_sq_diag_iff hconn hcard c₀).mp (hallV1 c₀ hc₀)
      refine ⟨c₀, ?_, hstar⟩
      dsimp only [V₁]; ext v; simp only [Finset.mem_singleton]
      refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hc₀⟩; by_contra hne
      have hadj' : G.Adj c₀ v := by
        rw [hstar, SimpleGraph.starGraph_adj]; exact ⟨Ne.symm hne, Or.inl rfl⟩
      exact c.valid hadj' ((Finset.mem_filter.mp hc₀).2.trans (Finset.mem_filter.mp hv).2.symm)
    · rintro ⟨c₀, hV1, rfl⟩ v hv
      rw [hV1, Finset.mem_singleton] at hv; subst hv
      exact (randicVertexEnergy_eq_sqrt_sq_diag_iff hconn hcard v).mpr rfl

end Lemma31AndCorollary34

/-! ### 3. Binomial Power Series Expansion and Truncated Polynomial Bounds
(Lemma 3.2 & Propositions 3.1–3.2) -/

section Lemma32AndPropositions31And32

variable {V : Type*} [Fintype V]

private noncomputable def negHalfBinomAlt (k : ℕ) : ℝ :=
  Ring.choose (-1 / 2 : ℝ) k * (-1 : ℝ) ^ k

private lemma negHalfBinomAlt_zero : negHalfBinomAlt 0 = 1 := by simp [negHalfBinomAlt]

private lemma negHalfBinomAlt_succ (k : ℕ) :
    negHalfBinomAlt (k + 1) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * negHalfBinomAlt k := by
  have hrec := Ring.choose_add_smul_choose (-1 / 2 - (k : ℝ)) 1 k
  rw [show 1 + k = k + 1 from Nat.add_comm 1 k, show -1 / 2 - (k : ℝ) + (k : ℝ) = -1 / 2 by ring,
    Nat.choose_succ_self_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hrec
  dsimp [negHalfBinomAlt]; have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have hmul :
      ((k : ℝ) + 1) * (Ring.choose (-1 / 2 : ℝ) (k + 1) * (-1 : ℝ) ^ (k + 1)) =
        ((k : ℝ) + 1 / 2) * (Ring.choose (-1 / 2 : ℝ) k * (-1 : ℝ) ^ k) := by
    calc
      ((k : ℝ) + 1) * (Ring.choose (-1 / 2 : ℝ) (k + 1) * (-1 : ℝ) ^ (k + 1))
          = (((k : ℝ) + 1) * Ring.choose (-1 / 2 : ℝ) (k + 1)) * (-1 : ℝ) ^ (k + 1) := by ring
      _ = (Ring.choose (-1 / 2 : ℝ) k * (-1 / 2 - (k : ℝ))) * ((-1 : ℝ) ^ k * (-1 : ℝ)) := by
          rw [hrec, pow_succ]
      _ = ((k : ℝ) + 1 / 2) * (Ring.choose (-1 / 2 : ℝ) k * (-1 : ℝ) ^ k) := by ring
  field_simp [h2k2]; linarith

private lemma negHalfBinomAlt_nonneg (k : ℕ) : 0 ≤ negHalfBinomAlt k := by
  induction k with
  | zero => rw [negHalfBinomAlt_zero]; norm_num
  | succ k ih => rw [negHalfBinomAlt_succ]; exact mul_nonneg (by positivity) ih

private lemma negHalfBinomAlt_sq_le (k : ℕ) :
    negHalfBinomAlt k ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => rw [negHalfBinomAlt_zero]; norm_num
  | succ k ih =>
    rw [negHalfBinomAlt_succ, mul_pow]
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hratio :
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) h2]; nlinarith
    calc
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * negHalfBinomAlt k ^ 2
          ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul hratio ih (sq_nonneg _) (by positivity)
      _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp [h1.ne', h2.ne']; ring

private lemma tendsto_negHalfBinomAlt :
    Filter.Tendsto negHalfBinomAlt Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat
  have hsqrt :
      Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    negHalfBinomAlt_nonneg (fun k ↦ Real.le_sqrt_of_sq_le (negHalfBinomAlt_sq_le k))

private lemma halfBinomAlt_succ (k : ℕ) :
    Ring.choose (1 / 2 : ℝ) (k + 1) * (-1 : ℝ) ^ (k + 1) =
      negHalfBinomAlt (k + 1) - negHalfBinomAlt k := by
  have hrec := Ring.choose_succ_succ (-1 / 2 : ℝ) k
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hrec
  dsimp [negHalfBinomAlt]; rw [hrec, pow_succ]; ring

private lemma hasSum_halfBinom_neg_one :
    HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * (-1 : ℝ) ^ k) 0 := by
  have h0 :
      (0 : ℝ) = -1 + ∑ i ∈ Finset.range 1, Ring.choose (1 / 2 : ℝ) i * (-1 : ℝ) ^ i := by simp
  rw [h0, ← hasSum_nat_add_iff 1]
  have hneg :
      HasSum (fun k : ℕ ↦ -(Ring.choose (1 / 2 : ℝ) (k + 1) * (-1 : ℝ) ^ (k + 1))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart :
          (fun n : ℕ ↦
            ∑ k ∈ Finset.range n, -(Ring.choose (1 / 2 : ℝ) (k + 1) * (-1 : ℝ) ^ (k + 1))) =
          fun n : ℕ ↦ 1 - negHalfBinomAlt n := by
        ext n; induction n with
        | zero => simp [negHalfBinomAlt_zero]
        | succ n ih => rw [Finset.sum_range_succ, ih, halfBinomAlt_succ]; ring
      rw [hpart]; simpa using tendsto_const_nhds.sub tendsto_negHalfBinomAlt
    · intro k; rw [halfBinomAlt_succ, negHalfBinomAlt_succ]
      have hle : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [negHalfBinomAlt_nonneg k]
  simpa using hneg.neg

private lemma hasSum_halfBinom_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * t ^ k) ((1 + t) ^ ((1 : ℝ) / 2)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [show ((1 + (-1 : ℝ)) ^ ((1 : ℝ) / 2)) = 0 by norm_num]; exact hasSum_halfBinom_neg_one
  · have hnorm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨hgt, by linarith [ht.2]⟩
    have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hnorm
    simpa [binomialSeries, mul_comm] using
      Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ)).hasSum hball

/-- Binomial power series summability for Randić vertex energy:
$\mathrm{HasSum}(k \mapsto \binom{1/2}{k} ((R(G)^2 - I)^k)_{vv},\; \mathcal{RE}_G(v))$. -/
theorem randicVertexEnergy_hasSum_binomial [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    HasSum
      (fun k : ℕ ↦
        Ring.choose (1 / 2 : ℝ) k * (((randicMatrix G) ^ 2 - (1 : Matrix V V ℝ)) ^ k) v v)
      (randicVertexEnergy G v) := by
  have hterm :
      ∀ j : V,
        HasSum
          (fun k : ℕ ↦ eigMat G v j ^ 2 * (Ring.choose (1 / 2 : ℝ) k * (eigVal G j ^ 2 - 1) ^ k))
          (eigMat G v j ^ 2 * |eigVal G j|) := by
    intro j
    have habs1 : |eigVal G j| ≤ 1 := abs_eigVal_le_one G j
    have hsq_le : eigVal G j ^ 2 ≤ 1 := by
      nlinarith [sq_abs (eigVal G j), abs_nonneg (eigVal G j)]
    have ht_mem : eigVal G j ^ 2 - 1 ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨by linarith [sq_nonneg (eigVal G j)], by linarith⟩
    have hs := (hasSum_halfBinom_Icc ht_mem).mul_left (eigMat G v j ^ 2)
    rw [show (1 + (eigVal G j ^ 2 - 1)) ^ ((1 : ℝ) / 2) = |eigVal G j| by
      rw [show 1 + (eigVal G j ^ 2 - 1) = eigVal G j ^ 2 by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]] at hs
    exact hs
  have hsum_all := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset V)) ↦ hterm j
  have heq_fn :
      (fun k : ℕ ↦
        ∑ j : V, eigMat G v j ^ 2 * (Ring.choose (1 / 2 : ℝ) k * (eigVal G j ^ 2 - 1) ^ k)) =
      fun k : ℕ ↦
        Ring.choose (1 / 2 : ℝ) k * (((randicMatrix G) ^ 2 - (1 : Matrix V V ℝ)) ^ k) v v := by
    ext k; let q : ℝ[X] := (Polynomial.X ^ 2 - (1 : ℝ[X])) ^ k
    have hpow : (((randicMatrix G) ^ 2 - (1 : Matrix V V ℝ)) ^ k) v v =
        ∑ j : V, eigMat G v j ^ 2 * (eigVal G j ^ 2 - 1) ^ k := by
      rw [show (((randicMatrix G) ^ 2 - (1 : Matrix V V ℝ)) ^ k) =
          Polynomial.aeval (randicMatrix G) q by simp [q],
        randicMatrix_eq_eigMat G, aeval_orth_conj_diagonal (eigMat_mul_transpose G) (eigVal G) q]
      simp only [q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq_fn, ← randicVertexEnergy_eq_sum_eigMat G v] at hsum_all; exact hsum_all

/-- Binomial power series expansion of Randić vertex energy:
$\mathcal{RE}_G(v) = \sum_{k=0}^\infty \binom{1/2}{k} ((R(G)^2 - I)^k)_{vv}$. -/
theorem randicVertexEnergy_eq_tsum_binomial [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v =
      ∑' k : ℕ,
        Ring.choose (1 / 2 : ℝ) k * (((randicMatrix G) ^ 2 - (1 : Matrix V V ℝ)) ^ k) v v :=
  (randicVertexEnergy_hasSum_binomial G v).tsum_eq.symm

/-- Linear truncated-series upper bound:
$\mathcal{RE}_G(v) \le \frac{1}{2}\left(\frac{1}{d_v}\sum_{u \sim v} \frac{1}{d_u} + 1\right)$.
-/
theorem randicVertexEnergy_le_half_sq_diag_add_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v ≤
      (1 / 2 : ℝ) *
        ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) + 1) := by
  rw [randicVertexEnergy_eq_sum_eigMat, ← randicMatrix_sq_diag_eq G v,
    randicMatrix_pow_diag_eq_sum_eigMat G 2 v]
  calc
    ∑ j : V, eigMat G v j ^ 2 * |eigVal G j|
        ≤ ∑ j : V, eigMat G v j ^ 2 * ((1 / 2 : ℝ) * (eigVal G j ^ 2 + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsq : |eigVal G j| ^ 2 = eigVal G j ^ 2 := sq_abs (eigVal G j)
          nlinarith [sq_nonneg (|eigVal G j| - 1)]
    _ = (1 / 2 : ℝ) *
          ((∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 2) + ∑ j : V, eigMat G v j ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 / 2 : ℝ) * ((∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 2) + 1) := by
          rw [eigMat_row_sq_sum G v]

/-- Quadratic truncated-series upper bound:
$\mathcal{RE}_G(v) \le \frac{3}{8} + \frac{3}{4}(R^2)_{vv} - \frac{1}{8}(R^4)_{vv}$. -/
theorem randicVertexEnergy_le_three_eighths_bound [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v ≤
      (3 / 8 : ℝ) +
        (3 / 4 : ℝ) *
          ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) -
        (1 / 8 : ℝ) *
          ∑ w : V, (1 / ((G.degree v : ℝ) * G.degree w)) *
            (∑ k ∈ G.neighborFinset v ∩ G.neighborFinset w, (1 / (G.degree k : ℝ))) ^ 2 := by
  rw [randicVertexEnergy_eq_sum_eigMat, ← randicMatrix_sq_diag_eq G v,
    ← randicMatrix_pow_four_diag_eq G v, randicMatrix_pow_diag_eq_sum_eigMat G 2 v,
    randicMatrix_pow_diag_eq_sum_eigMat G 4 v]
  calc
    ∑ j : V, eigMat G v j ^ 2 * |eigVal G j|
        ≤ ∑ j : V,
            eigMat G v j ^ 2 *
              ((3 / 8 : ℝ) + (3 / 4 : ℝ) * eigVal G j ^ 2 - (1 / 8 : ℝ) * eigVal G j ^ 4) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have habs1 : |eigVal G j| ≤ 1 := abs_eigVal_le_one G j
          have ha_nn : 0 ≤ |eigVal G j| := abs_nonneg _
          have hsq2 : |eigVal G j| ^ 2 = eigVal G j ^ 2 := sq_abs (eigVal G j)
          have hsq4 : |eigVal G j| ^ 4 = eigVal G j ^ 4 := by
            rw [show |eigVal G j| ^ 4 = (|eigVal G j| ^ 2) ^ 2 by ring, hsq2]; ring
          have hfac : 0 ≤ (1 - |eigVal G j|) ^ 3 * (3 + |eigVal G j|) :=
            mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
          have hid :
              (1 - |eigVal G j|) ^ 3 * (3 + |eigVal G j|) =
                8 * ((3 / 8 : ℝ) + (3 / 4 : ℝ) * eigVal G j ^ 2 -
                  (1 / 8 : ℝ) * eigVal G j ^ 4 - |eigVal G j|) := by
            linear_combination 6 * hsq2 - hsq4
          linarith
    _ = (3 / 8 : ℝ) * (∑ j : V, eigMat G v j ^ 2) +
          (3 / 4 : ℝ) * (∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 2) -
          (1 / 8 : ℝ) * (∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 4) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (3 / 8 : ℝ) +
          (3 / 4 : ℝ) * (∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 2) -
          (1 / 8 : ℝ) * (∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 4) := by
          rw [eigMat_row_sq_sum G v, mul_one]

end Lemma32AndPropositions31And32

end Papers.arxiv_2509_22539
