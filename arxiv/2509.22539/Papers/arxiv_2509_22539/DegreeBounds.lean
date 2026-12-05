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

public import Papers.arxiv_2509_22539.Defs
public import Papers.arxiv_2509_22539.Spectrum
public import Papers.arxiv_2509_22539.UpperBounds
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Degree-Sum Upper Bound and Regular Graph Bounds (Theorem 3.6 & Corollary 3.1)

This module formalizes Theorem 3.6 and Corollary 3.1 of Idweep J. Gogoi, J. Buragohain, A. Bharali,
and E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`), including the $4 \times 4$
rook's graph counterexample $K_4 \square K_4$ to the claimed necessity of $G \cong K_n$ for
equality in Corollary 3.1:

1. **Degree-sum upper bound (Theorem 3.6)**: for a connected graph $G$ with $n \ge 2$ vertices and
   $m$ edges,
   $$\mathcal{RE}_G(v) \le \frac{d_v}{2m} + \sqrt{\left(\frac{1}{d_v} \sum_{u \sim v} \frac{1}{d_u}
   - \frac{d_v}{2m}\right)\left(1 - \frac{d_v}{2m}\right)},$$
   attained at every vertex of $K_n$ and at the center of $S_n$.
2. **Regular-graph specialization and counterexample (Corollary 3.1)**: for a connected
   $k$-regular graph $G$ on $n \ge 2$ vertices,
   $$\mathcal{RE}_G(v) \le \frac{1}{n} + \sqrt{\left(\frac{1}{k} - \frac{1}{n}\right)
   \left(1 - \frac{1}{n}\right)},$$
   attained for $K_n$, and also attained by the $6$-regular $16$-vertex rook's graph
   $K_4 \square K_4 \not\cong K_{16}$.

## Main declarations

- `randicVertexEnergy_le_degree_bound`, `randicVertexEnergy_eq_degree_bound_of_completeGraph`,
  `randicVertexEnergy_eq_degree_bound_of_starGraph` (Theorem 3.6).
- `randicVertexEnergy_le_of_isRegularOfDegree`, `randicVertexEnergy_eq_of_completeGraph_regular`,
  `rookFourGraph`, `rookFourGraph_def`, `rookFourGraph_counterexample_cor31` (Corollary 3.1).

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 3, Theorem 3.6 and Corollary 3.1 (lines 209–237).

## Formalization Notes

See `README.md#formalization-notes` regarding Corollary 3.1: equality holds for all vertices of
the connected $6$-regular $16$-vertex rook's graph $K_4 \square K_4 \not\cong K_{16}$
(`rookFourGraph_counterexample_cor31`), falsifying the source claim that equality holds *only if*
$G \cong K_n$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

section DegreeBoundAndRegularGraphs

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact degree_pos_of_adj G hadj

private lemma exists_smul_eq_of_randicMatrix_mulVec_eq_self {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {z : V → ℝ} (hz : randicMatrix G *ᵥ z = z) :
    ∃ c : ℝ, z = c • (fun v : V ↦ Real.sqrt (G.degree v)) := by
  let w : V → ℝ := fun v ↦ z v / Real.sqrt (G.degree v)
  have hdeg_pos : ∀ v : V, (0 : ℝ) < G.degree v := fun v ↦
    Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
  have hsqrt_ne : ∀ v : V, Real.sqrt (G.degree v) ≠ 0 := fun v ↦
    (Real.sqrt_pos.mpr (hdeg_pos v)).ne'
  have hz_eq : ∀ v : V, z v = w v * Real.sqrt (G.degree v) := fun v ↦
    (div_mul_cancel₀ (z v) (hsqrt_ne v)).symm
  have hharm : ∀ u : V, ∑ v ∈ G.neighborFinset u, (w u - w v) = 0 := by
    intro u
    have hrow := congrFun hz u
    simp only [Matrix.mulVec, dotProduct] at hrow
    have hsum_nbr :
        (∑ v : V, randicMatrix G u v * z v) =
          (1 / Real.sqrt (G.degree u)) * ∑ v ∈ G.neighborFinset u, w v := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        rw [randicMatrix_apply_of_adj G hadj, hz_eq v, Real.sqrt_mul (hdeg_pos u).le]
        field_simp [hsqrt_ne v]
      · intro v _ hv
        have hnot : ¬ G.Adj u v := by simpa [SimpleGraph.mem_neighborFinset] using hv
        simp [randicMatrix_apply, hnot]
    rw [hsum_nbr, hz_eq u] at hrow
    have hsum_eq : ∑ v ∈ G.neighborFinset u, w v = (G.degree u : ℝ) * w u := by
      have hmul := congrArg (· * Real.sqrt (G.degree u)) hrow
      have hsq : Real.sqrt (G.degree u) ^ 2 = (G.degree u : ℝ) := Real.sq_sqrt (hdeg_pos u).le
      field_simp [hsqrt_ne u] at hmul
      rw [hsq] at hmul
      exact hmul
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      hsum_eq, sub_self]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hadj_eq : ∀ {u v : V}, w u = w v₀ → G.Adj u v → w v = w v₀ := by
    intro u v hu hadj
    have hnonneg : ∀ y ∈ G.neighborFinset u, 0 ≤ w u - w y := fun y _ ↦ by
      linarith [hv₀ y (Finset.mem_univ y)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hharm u) v
      ((G.mem_neighborFinset u v).mpr hadj)
    linarith
  have hwalk : ∀ {u v : V}, G.Walk u v → w u = w v₀ → w v = w v₀ := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih => intro ha; exact ih (hadj_eq ha hadj)
  have hall : ∀ v : V, w v = w v₀ := fun v ↦
    let ⟨p⟩ := hconn.preconnected v₀ v
    hwalk p rfl
  exact ⟨w v₀, funext fun v ↦ by simp only [Pi.smul_apply, smul_eq_mul, hz_eq v, hall v]⟩

private lemma randicEigenvalues_eq_eigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    randicEigenvalues G i =
      (isHermitian_randicMatrix G).eigenvalues
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i) := by
  rw [randicEigenvalues_eq_eigenvalues₀, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

private lemma eigenvectorUnitary_mul_transpose_self [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((isHermitian_randicMatrix G).eigenvectorUnitary : Matrix V V ℝ) *
      ((isHermitian_randicMatrix G).eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
  have hu := Unitary.coe_mul_star_self (isHermitian_randicMatrix G).eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu

private lemma randicMatrix_spectral_decomp [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randicMatrix G =
      ((isHermitian_randicMatrix G).eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (isHermitian_randicMatrix G).eigenvalues *
        ((isHermitian_randicMatrix G).eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_randicMatrix G).spectral_theorem

private lemma eigenvectorUnitary_row_sq_sum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∑ j : V, ((isHermitian_randicMatrix G).eigenvectorUnitary.1 v j) ^ 2 = 1 := by
  have hvv := congrFun (congrFun (eigenvectorUnitary_mul_transpose_self G) v) v
  simpa [Matrix.mul_apply, sq] using hvv

private lemma eigenvectorUnitary_zero_sq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ((isHermitian_randicMatrix G).eigenvectorUnitary.1 v
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) ⟨0, by omega⟩)) ^ 2 =
      (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let j₀ : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) ⟨0, by omega⟩
  have hj₀_eig : hH.eigenvalues j₀ = 1 := by
    rw [← randicEigenvalues_eq_eigenvalues]
    exact randicEigenvalues_zero_eq_one hconn hcard
  have hmul := hH.mulVec_eigenvectorBasis j₀
  rw [hj₀_eig, one_smul] at hmul
  have hvec : (hH.eigenvectorBasis j₀).ofLp = fun u : V ↦ hH.eigenvectorUnitary.1 u j₀ := rfl
  rw [hvec] at hmul
  obtain ⟨c, hc⟩ := exists_smul_eq_of_randicMatrix_mulVec_eq_self hconn hcard hmul
  have hcol_norm : ∑ u : V, (hH.eigenvectorUnitary.1 u j₀) ^ 2 = 1 := by
    have hu := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hjj := congrFun (congrFun hu j₀) j₀
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, sq] using hjj
  have hc_sq : c ^ 2 * (2 * (G.edgeFinset.card : ℝ)) = 1 := by
    rw [← hcol_norm]
    have hsum_deg :
        (∑ u : V, (hH.eigenvectorUnitary.1 u j₀) ^ 2) = c ^ 2 * ∑ u : V, (G.degree u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcu := congrFun hc u
      simp only [Pi.smul_apply, smul_eq_mul] at hcu
      rw [hcu, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hsum_deg]
    congr 1
    exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
  have hcv := congrFun hc v
  simp only [Pi.smul_apply, smul_eq_mul] at hcv
  rw [hcv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), eq_one_div_of_mul_eq_one_left hc_sq]
  ring

private lemma absRandicMatrix_eq_of_annihilating_poly [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset ℝ) (p : ℝ[X])
    (hp_ann : Polynomial.aeval (randicMatrix G) p = 0)
    (hp_roots : ∀ x : ℝ, p.eval x = 0 → x ∈ s)
    (q : ℝ[X]) (hq : ∀ x ∈ s, |x| = q.eval x) :
    absRandicMatrix G = Polynomial.aeval (randicMatrix G) q := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let b := hH.eigenvectorBasis
  have hspec : spectrum ℝ (randicMatrix G) ⊆ (s : Set ℝ) := by
    intro μ hμ
    rw [hH.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨u, rfl⟩ := hμ
    refine Finset.mem_coe.mpr (hp_roots _ ?_)
    have hmul := hH.mulVec_eigenvectorBasis u
    have hpow :
        ∀ k : ℕ, (randicMatrix G) ^ k *ᵥ (b u).ofLp = (hH.eigenvalues u ^ k) • (b u).ofLp := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul, smul_smul,
          ← pow_succ]
    have haeval_all :
        ∀ q' : ℝ[X],
          Polynomial.aeval (randicMatrix G) q' *ᵥ (b u).ofLp =
            (q'.eval (hH.eigenvalues u)) • (b u).ofLp := by
      intro q'
      induction q' using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul, hp₁, hp₂]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]
    have haeval := haeval_all p
    rw [hp_ann, Matrix.zero_mulVec] at haeval
    by_contra hne
    have h0 := congrArg ((p.eval (hH.eigenvalues u))⁻¹ • ·) haeval.symm
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] at h0
    have hnorm := b.norm_eq_one u
    have hb0 : b u = 0 := WithLp.ofLp_injective (p := 2) h0
    simp [hb0] at hnorm
  rw [absRandicMatrix_def, ← cfc_polynomial q (randicMatrix G) hH.isSelfAdjoint]
  exact cfc_congr fun x hx ↦ hq x (hspec hx)

private lemma starGraph_sq_diag [DecidableEq V] (hcard : 2 ≤ Fintype.card V) (c : V) :
    (1 / ((SimpleGraph.starGraph c).degree c : ℝ)) *
      ∑ u ∈ (SimpleGraph.starGraph c).neighborFinset c,
        (1 / ((SimpleGraph.starGraph c).degree u : ℝ)) = 1 := by
  have hdeg_c : ((SimpleGraph.starGraph c).degree c : ℝ) = (Fintype.card V - 1 : ℕ) := by simp
  have hne0 : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnbr : (SimpleGraph.starGraph c).neighborFinset c = Finset.univ.erase c := by
    ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, eq_comm]
  rw [hnbr, hdeg_c]
  have hterm :
      ∀ u ∈ Finset.univ.erase c,
        (1 / ((SimpleGraph.starGraph c).degree u : ℝ)) = 1 := fun u hu ↦ by
    simp [SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hu).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hne0

/-- Degree-sum upper bound: for a connected graph `G` with $n \ge 2$ vertices and $m$ edges,
every vertex `v` satisfies
$$\mathcal{RE}_G(v) \le \frac{d_v}{2m} + \sqrt{\left(\frac{1}{d_v}\sum_{u \sim v}\frac{1}{d_u} -
\frac{d_v}{2m}\right)\left(1 - \frac{d_v}{2m}\right)}.$$ -/
theorem randicVertexEnergy_le_degree_bound [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    randicVertexEnergy G v ≤
      (G.degree v : ℝ) / (2 * G.edgeFinset.card) +
        Real.sqrt
          (((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
              (G.degree v : ℝ) / (2 * G.edgeFinset.card)) *
            (1 - (G.degree v : ℝ) / (2 * G.edgeFinset.card))) := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let j₀ : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) ⟨0, by omega⟩
  have hj₀_eig : hH.eigenvalues j₀ = 1 := by
    rw [← randicEigenvalues_eq_eigenvalues]
    exact randicEigenvalues_zero_eq_one hconn hcard
  have hj₀_sq := eigenvectorUnitary_zero_sq hconn hcard v
  let S := Finset.univ.erase j₀
  have hsum_S1 :
      ∑ j ∈ S, (hH.eigenvectorUnitary.1 v j) ^ 2 =
        1 - (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
    have h := Finset.add_sum_erase Finset.univ (fun j : V ↦ (hH.eigenvectorUnitary.1 v j) ^ 2)
      (Finset.mem_univ j₀)
    rw [eigenvectorUnitary_row_sq_sum G v, hj₀_sq] at h
    linarith
  have hsum_S_abs :
      ∑ j ∈ S, (hH.eigenvectorUnitary.1 v j) ^ 2 * |hH.eigenvalues j| =
        randicVertexEnergy G v - (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j : V ↦ (hH.eigenvectorUnitary.1 v j) ^ 2 * |hH.eigenvalues j|)
      (Finset.mem_univ j₀)
    rw [← randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v, hj₀_eig, abs_one, mul_one,
      hj₀_sq] at h
    linarith
  have hsum_S_sq :
      ∑ j ∈ S, (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j ^ 2 =
        (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
          (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j : V ↦ (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j ^ 2)
      (Finset.mem_univ j₀)
    rw [← randicMatrix_pow_diag_eq_sum_sq_mul_pow G (eigenvectorUnitary_mul_transpose_self G)
          (randicMatrix_spectral_decomp G) 2 v,
      randicMatrix_sq_diag_eq G v, hj₀_eig, one_pow, mul_one, hj₀_sq] at h
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j : V ↦ hH.eigenvectorUnitary.1 v j)
    (fun j : V ↦ hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|)
  have hcs_lhs :
      (∑ j ∈ S, hH.eigenvectorUnitary.1 v j *
        (hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|)) =
        randicVertexEnergy G v - (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
    rw [← hsum_S_abs]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs_rhs :
      (∑ j ∈ S, (hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|) ^ 2) =
        (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
          (G.degree v : ℝ) / (2 * G.edgeFinset.card) := by
    rw [← hsum_S_sq]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]
  rw [hcs_lhs, hsum_S1, hcs_rhs] at hcs
  have hcs' :
      (randicVertexEnergy G v - (G.degree v : ℝ) / (2 * G.edgeFinset.card)) ^ 2 ≤
        ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
            (G.degree v : ℝ) / (2 * G.edgeFinset.card)) *
          (1 - (G.degree v : ℝ) / (2 * G.edgeFinset.card)) := by
    linarith [mul_comm (1 - (G.degree v : ℝ) / (2 * G.edgeFinset.card))
      ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
        (G.degree v : ℝ) / (2 * G.edgeFinset.card))]
  have hsqrt := Real.le_sqrt_of_sq_le hcs'
  linarith

private lemma randicMatrix_top_poly [DecidableEq V] (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) • (randicMatrix (⊤ : SimpleGraph V)) ^ 2 -
      ((Fintype.card V : ℝ) - 2) • randicMatrix (⊤ : SimpleGraph V) - 1 = 0 := by
  let K := (⊤ : SimpleGraph V)
  let n : ℝ := Fintype.card V
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hd_pos : 0 < n - 1 := by linarith
  have hdeg_nat : ∀ u : V, (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u := by
      ext w; simp [ne_comm]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hdeg : ∀ u : V, (K.degree u : ℝ) = n - 1 := fun u ↦ by
    simp [K, n, hdeg_nat u, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  have hR_apply : ∀ u v : V, randicMatrix K u v = if u = v then 0 else 1 / (n - 1) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte, randicMatrix_apply_of_adj K huv, hdeg]
      rw [Real.sqrt_mul_self hd_pos.le]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
    sq, Matrix.mul_apply]
  have hsum :
      (∑ w : V, randicMatrix K u w * randicMatrix K w v) =
        if u = v then (n - 1) * ((1 / (n - 1)) * (1 / (n - 1)))
        else (n - 2) * ((1 / (n - 1)) * (1 / (n - 1))) := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [hR_apply u u, ↓reduceIte, zero_mul, zero_add]
      have hterm : ∀ w ∈ Finset.univ.erase u,
          randicMatrix K u w * randicMatrix K w u = (1 / (n - 1)) * (1 / (n - 1)) := by
        intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        rw [hR_apply u w, hR_apply w u, ite_eq_right_iff.mpr fun h ↦ False.elim (hwu.symm h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hwu h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      simp [n]
    · simp only [huv, ↓reduceIte]
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
      simp only [hR_apply u u, hR_apply v v, ↓reduceIte, zero_mul, mul_zero, zero_add]
      have hterm : ∀ w ∈ (Finset.univ.erase u).erase v,
          randicMatrix K u w * randicMatrix K w v = (1 / (n - 1)) * (1 / (n - 1)) := by
        intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [hR_apply u w, hR_apply w v, ite_eq_right_iff.mpr fun h ↦ False.elim (hwu.symm h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hwv h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V - 1),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      dsimp [n]
      ring
  rw [hsum, hR_apply u v]
  by_cases huv : u = v <;> simp only [huv, ↓reduceIte] <;> field_simp [hd_pos.ne'] <;> ring

private lemma randicVertexEnergy_top [DecidableEq V] (hcard : 2 ≤ Fintype.card V) (v : V) :
    randicVertexEnergy (⊤ : SimpleGraph V) v = 2 / (Fintype.card V : ℝ) := by
  let K := (⊤ : SimpleGraph V)
  let n : ℝ := Fintype.card V
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hd_pos : 0 < n - 1 := by linarith
  have hn_pos : 0 < n := by linarith
  let p : ℝ[X] := Polynomial.C (n - 1) * Polynomial.X ^ 2 - Polynomial.C (n - 2) * Polynomial.X - 1
  have hp_ann : Polynomial.aeval (randicMatrix K) p = 0 := by
    simp only [p, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_pow, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    exact randicMatrix_top_poly hcard
  let q : ℝ[X] := Polynomial.C ((n - 2) / n) * Polynomial.X + Polynomial.C (2 / n)
  have habs := absRandicMatrix_eq_of_annihilating_poly K ({1, -1 / (n - 1)} : Finset ℝ) p hp_ann
    (fun x hx ↦ by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
      have hfac : (x - 1) * ((n - 1) * x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; field_simp [hd_pos.ne']; linarith)
    q
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [abs_one, q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hn_pos.ne']; ring
      · rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hd_pos)]
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hn_pos.ne', hd_pos.ne']; ring)
  rw [randicVertexEnergy_def, habs]
  simp only [q, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  rw [randicMatrix_apply_self]
  ring

/-- Equality holds in `randicVertexEnergy_le_degree_bound` when `G = (⊤ : SimpleGraph V)` with
`2 ≤ Fintype.card V`. -/
theorem randicVertexEnergy_eq_degree_bound_of_completeGraph [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (htop : G = (⊤ : SimpleGraph V)) (v : V) :
    randicVertexEnergy G v =
      (G.degree v : ℝ) / (2 * G.edgeFinset.card) +
        Real.sqrt
          (((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) -
              (G.degree v : ℝ) / (2 * G.edgeFinset.card)) *
            (1 - (G.degree v : ℝ) / (2 * G.edgeFinset.card))) := by
  subst htop
  have htop_en : randicVertexEnergy (⊤ : SimpleGraph V) v = 2 / (Fintype.card V : ℝ) := by
    convert randicVertexEnergy_top hcard v
  rw [htop_en]
  let n : ℝ := Fintype.card V
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hd_pos : 0 < n - 1 := by linarith
  have hn_pos : 0 < n := by linarith
  have hdeg_nat : ∀ u : V, (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u := by
      ext w; simp [ne_comm]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hdeg : ∀ u : V, ((⊤ : SimpleGraph V).degree u : ℝ) = n - 1 := fun u ↦ by
    simp [n, hdeg_nat u, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  have h2m : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) = n * (n - 1) := by
    have hsum :
        ∑ u : V, ((⊤ : SimpleGraph V).degree u : ℝ) =
          2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
      exact_mod_cast (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
    rw [← hsum]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  have hnbr :
      (1 / ((⊤ : SimpleGraph V).degree v : ℝ)) *
        ∑ u ∈ (⊤ : SimpleGraph V).neighborFinset v, (1 / ((⊤ : SimpleGraph V).degree u : ℝ)) =
        1 / (n - 1) := by
    simp only [hdeg, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  rw [hnbr, hdeg v, h2m]
  have hp : (n - 1) / (n * (n - 1)) = 1 / n := by field_simp [hn_pos.ne', hd_pos.ne']
  rw [hp]
  have hprod : (1 / (n - 1) - 1 / n) * (1 - 1 / n) = (1 / n) ^ 2 := by
    field_simp [hn_pos.ne', hd_pos.ne']; ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  ring

/-- Equality holds in `randicVertexEnergy_le_degree_bound` when `G = SimpleGraph.starGraph c` at
its center `c`. -/
theorem randicVertexEnergy_eq_degree_bound_of_starGraph [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) {c : V}
    (hstar : G = SimpleGraph.starGraph c) :
    randicVertexEnergy G c =
      (G.degree c : ℝ) / (2 * G.edgeFinset.card) +
        Real.sqrt
          (((1 / (G.degree c : ℝ)) * ∑ u ∈ G.neighborFinset c, (1 / (G.degree u : ℝ)) -
              (G.degree c : ℝ) / (2 * G.edgeFinset.card)) *
            (1 - (G.degree c : ℝ) / (2 * G.edgeFinset.card))) := by
  subst hstar
  let S := SimpleGraph.starGraph c
  rw [randicVertexEnergy_eq_one_of_isStarCenter hcard rfl]
  have hdeg_c : (S.degree c : ℝ) = (Fintype.card V - 1 : ℕ) := by simp [S]
  have hne0 : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnbr_sum :
      (1 / (S.degree c : ℝ)) * ∑ u ∈ S.neighborFinset c, (1 / (S.degree u : ℝ)) = 1 := by
    convert starGraph_sq_diag hcard c
  have h2m : 2 * (S.edgeFinset.card : ℝ) = 2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have hsum : ∑ u : V, (S.degree u : ℝ) = 2 * (S.edgeFinset.card : ℝ) := by
      exact_mod_cast S.sum_degrees_eq_twice_card_edges
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), hdeg_c]
    have hrest : ∑ u ∈ Finset.univ.erase c, (S.degree u : ℝ) = (Fintype.card V - 1 : ℕ) := by
      have hterm : ∀ u ∈ Finset.univ.erase c, (S.degree u : ℝ) = 1 := fun u hu ↦ by
        simp only [S]
        norm_cast
        convert SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hu).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hrest]; ring
  rw [hnbr_sum, hdeg_c, h2m]
  have hp : ((Fintype.card V - 1 : ℕ) : ℝ) / (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) = 1 / 2 := by
    field_simp [hne0]
  rw [hp]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsq4]

/-- Regular-graph specialization: for a connected $k$-regular graph `G` with $n \ge 2$ vertices,
$$\mathcal{RE}_G(v) \le \frac{1}{n} + \sqrt{\left(\frac{1}{k} - \frac{1}{n}\right)\left(1 -
\frac{1}{n}\right)}.$$ -/
theorem randicVertexEnergy_le_of_isRegularOfDegree [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (v : V) :
    randicVertexEnergy G v ≤
      1 / (Fintype.card V : ℝ) +
        Real.sqrt ((1 / (k : ℝ) - 1 / (Fintype.card V : ℝ)) * (1 - 1 / (Fintype.card V : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by
    rw [← hreg.degree_eq v]
    exact Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have h2m : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    have hsum : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← hsum]; simp [hreg.degree_eq, Finset.sum_const, nsmul_eq_mul]
  have hp : (G.degree v : ℝ) / (2 * G.edgeFinset.card) = 1 / (Fintype.card V : ℝ) := by
    rw [hreg.degree_eq v, h2m]; field_simp [hk_pos.ne', hn_pos.ne']
  have hnbr :
      (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) = 1 / (k : ℝ) := by
    simp only [hreg.degree_eq, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hbound := randicVertexEnergy_le_degree_bound hconn hcard v
  rwa [hp, hnbr] at hbound

/-- Equality holds in `randicVertexEnergy_le_of_isRegularOfDegree` when
`G = (⊤ : SimpleGraph V)` (`k = n - 1`). -/
theorem randicVertexEnergy_eq_of_completeGraph_regular [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (htop : G = (⊤ : SimpleGraph V)) (v : V) :
    randicVertexEnergy G v =
      1 / (Fintype.card V : ℝ) +
        Real.sqrt
          ((1 / ((Fintype.card V - 1 : ℕ) : ℝ) - 1 / (Fintype.card V : ℝ)) *
            (1 - 1 / (Fintype.card V : ℝ))) := by
  subst htop
  have htop_en : randicVertexEnergy (⊤ : SimpleGraph V) v = 2 / (Fintype.card V : ℝ) := by
    convert randicVertexEnergy_top hcard v
  rw [htop_en]
  let n : ℝ := Fintype.card V
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hd_pos : 0 < n - 1 := by linarith
  have hn_pos : 0 < n := by linarith
  have hd_cast : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
    simp [n, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  rw [hd_cast]
  have hprod : (1 / (n - 1) - 1 / n) * (1 - 1 / n) = (1 / n) ^ 2 := by
    field_simp [hn_pos.ne', hd_pos.ne']; ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  ring

/-- The $4 \times 4$ rook's graph $K_4 \square K_4$ on `Fin 4 × Fin 4`. -/
def rookFourGraph : SimpleGraph (Fin 4 × Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))

/-- Definitional expansion of `rookFourGraph`. -/
theorem rookFourGraph_def :
    rookFourGraph = (⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4)) := by rfl

private def rookFourAdjB (u v : Fin 4 × Fin 4) : Bool :=
  (u.1 != v.1 && u.2 == v.2) || (u.2 != v.2 && u.1 == v.1)

private lemma rookFourGraph_adj_iff (u v : Fin 4 × Fin 4) :
    rookFourGraph.Adj u v ↔ rookFourAdjB u v = true := by
  rw [rookFourGraph_def, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj]
  simp [rookFourAdjB]

/-- Decidable adjacency instance for `rookFourGraph`. -/
instance instDecidableRelRookFourGraphAdj : DecidableRel rookFourGraph.Adj :=
  inferInstanceAs (DecidableRel ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).Adj)

private lemma rookFourGraph_regular : rookFourGraph.IsRegularOfDegree 6 := by
  intro v
  rw [← rookFourGraph.card_neighborFinset_eq_degree]
  have hcard :
      ∀ u : Fin 4 × Fin 4, (Finset.univ.filter fun w ↦ rookFourAdjB u w = true).card = 6 := by
    decide
  convert hcard v using 2
  ext w
  simp [SimpleGraph.mem_neighborFinset, rookFourGraph_adj_iff]

private lemma rookFourGraph_common_card (u v : Fin 4 × Fin 4) :
    (Finset.univ.filter fun w ↦ rookFourAdjB u w = true ∧ rookFourAdjB w v = true).card =
      if u = v then 6 else 2 := by
  revert u v
  decide

private lemma rookFourGraph_sq_eq :
    18 • (randicMatrix rookFourGraph) ^ 2 =
      2 • 1 + Matrix.of (fun _ _ : Fin 4 × Fin 4 ↦ (1 : ℝ)) := by
  have hdeg : ∀ u : Fin 4 × Fin 4, (rookFourGraph.degree u : ℝ) = 6 := fun u ↦ by
    exact_mod_cast rookFourGraph_regular u
  have hR_apply :
      ∀ u v : Fin 4 × Fin 4,
        randicMatrix rookFourGraph u v = if rookFourAdjB u v = true then 1 / 6 else 0 := by
    intro u v
    by_cases hadj : rookFourAdjB u v = true
    · have h' := (rookFourGraph_adj_iff u v).mpr hadj
      simp only [hadj, ↓reduceIte, randicMatrix_apply_of_adj rookFourGraph h', hdeg]
      rw [Real.sqrt_mul_self (by norm_num)]
    · have h' : ¬ rookFourGraph.Adj u v := fun h ↦ hadj ((rookFourGraph_adj_iff u v).mp h)
      simp [randicMatrix_apply, hadj, h']
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    sq, Matrix.mul_apply]
  have hterm :
      ∀ w : Fin 4 × Fin 4,
        randicMatrix rookFourGraph u w * randicMatrix rookFourGraph w v =
          if rookFourAdjB u w = true ∧ rookFourAdjB w v = true then 1 / 36 else 0 := by
    intro w
    rw [hR_apply u w, hR_apply w v]
    by_cases h1 : rookFourAdjB u w = true <;> by_cases h2 : rookFourAdjB w v = true <;>
      simp [h1, h2]
    norm_num
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    rookFourGraph_common_card u v]
  by_cases huv : u = v <;> simp [huv] <;> norm_num

private lemma rookFourGraph_poly :
    (randicMatrix rookFourGraph - 1) * (9 • (randicMatrix rookFourGraph) ^ 2 - 1) = 0 := by
  let R := randicMatrix rookFourGraph
  let J : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  have hdeg : ∀ u : Fin 4 × Fin 4, (rookFourGraph.degree u : ℝ) = 6 := fun u ↦ by
    exact_mod_cast rookFourGraph_regular u
  have hRJ : R * J = J := by
    ext u v
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, R]
    have hsum :
        (∑ w : Fin 4 × Fin 4, randicMatrix rookFourGraph u w) =
          (rookFourGraph.degree u : ℝ) * (1 / 6) := by
      have hfilt :
          (∑ w : Fin 4 × Fin 4, randicMatrix rookFourGraph u w) =
            ∑ w ∈ rookFourGraph.neighborFinset u, (1 / 6 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hadj := (rookFourGraph.mem_neighborFinset u w).mp hw
          rw [randicMatrix_apply_of_adj rookFourGraph hadj, hdeg u, hdeg w,
            Real.sqrt_mul_self (by norm_num)]
        · intro w _ hw
          have hnot : ¬ rookFourGraph.Adj u w := by
            simpa [SimpleGraph.mem_neighborFinset] using hw
          simp [randicMatrix_apply, hnot]
      rw [hfilt, Finset.sum_const, rookFourGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsum, hdeg]; norm_num
  have hR2 : 18 • R ^ 2 = 2 • 1 + J := rookFourGraph_sq_eq
  have hR3 : 18 • R ^ 3 = 2 • R + J := by
    calc
      18 • R ^ 3 = R * (18 • R ^ 2) := by rw [pow_succ', Matrix.mul_smul]
      _ = R * (2 • 1 + J) := by rw [hR2]
      _ = 2 • R + R * J := by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = 2 • R + J := by rw [hRJ]
  have hlin : 18 • (R ^ 3 - R ^ 2) - 2 • (R - 1) = 0 := by
    rw [smul_sub, smul_sub, hR3, hR2]; abel
  have hfac :
      2 • ((R - 1) * (9 • R ^ 2 - 1)) = 18 • (R ^ 3 - R ^ 2) - 2 • (R - 1) := by
    have hmul : (R - 1) * (9 • R ^ 2 - 1) = 9 • R ^ 3 - 9 • R ^ 2 - R + 1 := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_smul_comm, ← pow_succ']
      abel
    rw [hmul]
    simp only [smul_add, smul_sub, smul_smul]
    abel
  ext u v
  have h0 := congrFun (congrFun (hfac.trans hlin) u) v
  simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h0 ⊢
  linarith

private lemma randicVertexEnergy_rookFourGraph (v : Fin 4 × Fin 4) :
    randicVertexEnergy rookFourGraph v = 3 / 8 := by
  let p : ℝ[X] := (Polynomial.X - 1) * (Polynomial.C 9 * Polynomial.X ^ 2 - 1)
  have hp_ann : Polynomial.aeval (randicMatrix rookFourGraph) p = 0 := by
    simp only [p, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [show (9 : ℝ) • (randicMatrix rookFourGraph ^ 2) =
      (9 : ℕ) • (randicMatrix rookFourGraph ^ 2) from Nat.cast_smul_eq_nsmul ℝ 9 _]
    exact rookFourGraph_poly
  let q : ℝ[X] := Polynomial.C (3 / 4 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (1 / 4 : ℝ)
  have habs := absRandicMatrix_eq_of_annihilating_poly rookFourGraph
    ({1, 1 / 3, -1 / 3} : Finset ℝ) p hp_ann
    (fun x hx ↦ by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at hx
      rcases mul_eq_zero.mp hx with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · have hsq : (3 * x - 1) * (3 * x + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hsq with h3 | h4
        · simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; linarith
        · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; linarith)
    q
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [q])
  rw [randicVertexEnergy_def, habs]
  simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  rw [randicMatrix_sq_diag_eq]
  have hdeg : ∀ u : Fin 4 × Fin 4, (rookFourGraph.degree u : ℝ) = 6 := fun u ↦ by
    exact_mod_cast rookFourGraph_regular u
  simp only [hdeg, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  norm_num

/-- Counterexample to the necessity of completeness for regular-graph equality: the $4 \times 4$
rook's graph `rookFourGraph = K_4 □ K_4` is a connected `6`-regular graph on `16` vertices that is
not isomorphic to $K_{16}$, yet all of its vertices attain the regular-graph upper bound (`3 / 8`).
-/
theorem rookFourGraph_counterexample_cor31 :
    rookFourGraph.Connected ∧
      rookFourGraph.IsRegularOfDegree 6 ∧
      Fintype.card (Fin 4 × Fin 4) = 16 ∧
      ¬ Nonempty (rookFourGraph ≃g (⊤ : SimpleGraph (Fin 4 × Fin 4))) ∧
      ∀ v : Fin 4 × Fin 4, randicVertexEnergy rookFourGraph v =
        1 / (16 : ℝ) + Real.sqrt ((1 / (6 : ℝ) - 1 / (16 : ℝ)) * (1 - 1 / (16 : ℝ))) := by
  refine ⟨?_, rookFourGraph_regular, by decide, ?_, ?_⟩
  · refine { preconnected := ?_, nonempty := ⟨(0, 0)⟩ }
    rw [rookFourGraph_def]
    exact SimpleGraph.connected_top.preconnected.boxProd SimpleGraph.connected_top.preconnected
  · rintro ⟨e⟩
    have hdeg := e.degree_eq (0, 0)
    have h1 : rookFourGraph.degree (0, 0) = 6 := rookFourGraph_regular (0, 0)
    have h2 : (⊤ : SimpleGraph (Fin 4 × Fin 4)).degree (e (0, 0)) = 15 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnbr :
          (⊤ : SimpleGraph (Fin 4 × Fin 4)).neighborFinset (e (0, 0)) =
            Finset.univ.erase (e (0, 0)) := by
        ext w; simp
      rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      decide
    omega
  · intro v
    rw [randicVertexEnergy_rookFourGraph v]
    have hprod : (1 / (6 : ℝ) - 1 / 16) * (1 - 1 / 16) = (5 / 16 : ℝ) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num)]
    norm_num

end DegreeBoundAndRegularGraphs

end Papers.arxiv_2509_22539
