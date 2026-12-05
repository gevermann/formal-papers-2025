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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2509_22539.Defs
public import Papers.arxiv_2509_22539.Spectrum

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Lower Bounds for Randić Vertex Energy (Theorems 3.7–3.9 & Corollary 3.2)

This module formalizes Theorems 3.7–3.9 and Corollary 3.2 of Idweep J. Gogoi, J. Buragohain,
A. Bharali, and E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`), Section 3
(lines 243–292):

1. **Quadratic diagonal lower bound (Theorem 3.7)**:
   $\mathcal{RE}_G(v) \ge \frac{1}{d_v} \sum_{u \sim v} \frac{1}{d_u}$, with global equality for
   all $v$ on connected graphs with $n \ge 2$ vertices if and only if $G \cong K_{n_1, n_2}$
   (`randicVertexEnergy_ge_sq_diag`, `randicVertexEnergy_eq_sq_diag_iff`), together with the
   per-vertex equality observation at the midpoint of $P_5$ (`pathFive_mid_counterexample_thm37`).
2. **Minimum vertex Randić energy (Corollary 3.2)**:
   $\mathcal{RE}_G(v) \ge \frac{1}{n - 1}$ for connected graphs with $n \ge 2$ vertices, attained
   at the leaves of the star graph $S_n$ (`one_div_card_sub_one_le_randicVertexEnergy`,
   `randicVertexEnergy_starGraph_leaf_eq_min`).
3. **Hölder-type lower bound (Theorem 3.8)**:
   $\mathcal{RE}_G(v) \ge ((R^2)_{vv})^{3/2} / ((R^4)_{vv})^{1/2}$
   (`randicVertexEnergy_ge_holder_bound`).
4. **Adjacent-vertex product lower bound (Theorem 3.9)**:
   $\mathcal{RE}_G(u)\,\mathcal{RE}_G(v) \ge \frac{1}{d_u d_v}$ for adjacent vertices $u \sim v$
   (`mul_randicVertexEnergy_ge_of_adj`).

## Main declarations

- `randicVertexEnergy_ge_sq_diag`, `randicVertexEnergy_eq_sq_diag_iff`,
  `pathFive_mid_counterexample_thm37` (Theorem 3.7).
- `one_div_card_sub_one_le_randicVertexEnergy`, `randicVertexEnergy_starGraph_leaf_eq_min`
  (Corollary 3.2).
- `randicVertexEnergy_ge_holder_bound` (Theorem 3.8).
- `mul_randicVertexEnergy_ge_of_adj` (Theorem 3.9).

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 3, Theorem 3.7, Corollary 3.2, Theorem 3.8, and Theorem 3.9
(lines 243–292).

## Formalization Notes

See `README.md#formalization-notes` regarding Theorem 3.7: global equality across all
vertices holds if and only if $G \cong K_{n_1, n_2}$ (`randicVertexEnergy_eq_sq_diag_iff`),
whereas per-vertex equality can hold on non-complete-bipartite graphs such as the midpoint of
$P_5$ (`pathFive_mid_counterexample_thm37`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

section SpectralHelpers

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact degree_pos_of_adj G hadj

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

private lemma randicMatrix_entry_eq_sum_eigMat [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    randicMatrix G u v = ∑ j : V, eigMat G u j * eigVal G j * eigMat G v j := by
  simpa only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    congrFun (congrFun (randicMatrix_eq_eigMat G) u) v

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

private lemma sum_eigVal_eq_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ j : V, eigVal G j = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [Fintype.sum_equiv e.symm _ (randicEigenvalues G) (fun j ↦ eigVal_eq_randicEigenvalues G j)]
  exact sum_randicEigenvalues_eq_zero G

private lemma absRandicMatrix_eq_of_annihilating_poly [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset ℝ) (p : ℝ[X])
    (hp_ann : Polynomial.aeval (randicMatrix G) p = 0)
    (hp_roots : ∀ x : ℝ, p.eval x = 0 → x ∈ s)
    (q : ℝ[X]) (hq : ∀ x ∈ s, |x| = q.eval x) :
    absRandicMatrix G = Polynomial.aeval (randicMatrix G) q := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let b := hH.eigenvectorBasis
  have hspec : spectrum ℝ (randicMatrix G) ⊆ (s : Set ℝ) := by
    intro μ hμ; rw [hH.spectrum_real_eq_range_eigenvalues] at hμ; obtain ⟨u, rfl⟩ := hμ
    refine Finset.mem_coe.mpr (hp_roots _ ?_)
    have hmul := hH.mulVec_eigenvectorBasis u
    have hpow :
        ∀ k : ℕ, (randicMatrix G) ^ k *ᵥ (b u).ofLp = (hH.eigenvalues u ^ k) • (b u).ofLp := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, ih, smul_smul,
          ← pow_succ']
    have haeval :
        ∀ r : ℝ[X], Polynomial.aeval (randicMatrix G) r *ᵥ (b u).ofLp =
          (r.eval (hH.eigenvalues u)) • (b u).ofLp := by
      intro r; induction r using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul, hp₁, hp₂]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]
    have hp0 := haeval p; rw [hp_ann, Matrix.zero_mulVec] at hp0; by_contra hne
    have h0 := congrArg ((p.eval (hH.eigenvalues u))⁻¹ • ·) hp0.symm
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] at h0
    have hb0 : b u = 0 := WithLp.ofLp_injective (p := 2) h0
    have hnorm := b.norm_eq_one u; simp [hb0] at hnorm
  rw [absRandicMatrix_def, ← cfc_polynomial q (randicMatrix G) hH.isSelfAdjoint]
  exact cfc_congr fun x hx ↦ hq x (hspec hx)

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
    intro u; have hrow := congrFun hz u; simp only [Matrix.mulVec, dotProduct] at hrow
    have hsum_nbr :
        (∑ v : V, randicMatrix G u v * z v) =
          (1 / Real.sqrt (G.degree u)) * ∑ v ∈ G.neighborFinset u, w v := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [randicMatrix_apply_of_adj G ((G.mem_neighborFinset u v).mp hv), hz_eq v,
          Real.sqrt_mul (hdeg_pos u).le]; field_simp [hsqrt_ne v]
      · intro v _ hv; simp [randicMatrix_apply, show ¬ G.Adj u v by
          simpa [SimpleGraph.mem_neighborFinset] using hv]
    rw [hsum_nbr, hz_eq u] at hrow
    have hsum_eq : ∑ v ∈ G.neighborFinset u, w v = (G.degree u : ℝ) * w u := by
      have hmul := congrArg (· * Real.sqrt (G.degree u)) hrow
      have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
        Real.mul_self_sqrt (hdeg_pos u).le
      field_simp [hsqrt_ne u] at hmul; rw [sq, hsq] at hmul; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      hsum_eq, sub_self]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hadj_eq : ∀ {u v : V}, w u = w v₀ → G.Adj u v → w v = w v₀ := by
    intro u v hu hadj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
      linarith [hv₀ y (Finset.mem_univ y)]).mp (hharm u) v ((G.mem_neighborFinset u v).mpr hadj)
    linarith
  have hwalk : ∀ {x y : V}, G.Walk x y → w x = w v₀ → w y = w v₀ := by
    intro x y p; induction p with
    | nil => exact id
    | @cons a b c hadj _ ih => intro ha; exact ih (hadj_eq ha hadj)
  have hall : ∀ v : V, w v = w v₀ := fun v ↦ let ⟨p⟩ := hconn.preconnected v₀ v; hwalk p rfl
  exact ⟨w v₀, funext fun v ↦ by simp only [Pi.smul_apply, smul_eq_mul, hz_eq v, hall v]⟩

private lemma exists_principal_eigIndex [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ j₀ : V,
      eigVal G j₀ = 1 ∧
      (∀ j : V, j ≠ j₀ → eigVal G j < 1) ∧
      (∀ u v : V, 0 < eigMat G u j₀ * eigMat G v j₀) ∧
      (∀ v : V, eigMat G v j₀ ^ 2 = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ))) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let j₀ : V := e ⟨0, by omega⟩
  have hj₀ : eigVal G j₀ = 1 := by
    rw [eigVal_eq_randicEigenvalues]; dsimp only [j₀, e]
    rw [Equiv.symm_apply_apply]; exact randicEigenvalues_zero_eq_one hconn hcard
  have hother_lt : ∀ j : V, j ≠ j₀ → eigVal G j < 1 := by
    intro j hj
    have hne : e.symm j ≠ ⟨0, by omega⟩ := fun h ↦ hj (by simpa [j₀] using congrArg e h)
    rw [eigVal_eq_randicEigenvalues]
    exact randicEigenvalues_one_lt_one hconn hcard (e.symm j)
      (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
  have hx_eig : randicMatrix G *ᵥ (fun u : V ↦ eigMat G u j₀) = fun u : V ↦ eigMat G u j₀ := by
    ext u; simp only [Matrix.mulVec, dotProduct, randicMatrix_mulVec_eigMat, hj₀, one_mul]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_randicMatrix_mulVec_eq_self hconn hcard hx_eig
  have hdeg2 : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hc_sq : c ^ 2 * (2 * (G.edgeFinset.card : ℝ)) = 1 := by
    rw [← eigMat_col_sq_sum G j₀, ← hdeg2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcu := congrFun hc u; simp only [Pi.smul_apply, smul_eq_mul] at hcu
    rw [hcu, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hc_sq
  have hprod_pos : ∀ u v : V, 0 < eigMat G u j₀ * eigMat G v j₀ := by
    intro u v; have hu := congrFun hc u; have hv := congrFun hc v
    simp only [Pi.smul_apply, smul_eq_mul] at hu hv
    have hdu : (0 : ℝ) < Real.sqrt (G.degree u) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard u))
    have hdv : (0 : ℝ) < Real.sqrt (G.degree v) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v))
    calc
      0 < c ^ 2 * (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)) :=
        mul_pos (sq_pos_of_ne_zero hc_ne) (mul_pos hdu hdv)
      _ = (c * Real.sqrt (G.degree u)) * (c * Real.sqrt (G.degree v)) := by ring
      _ = eigMat G u j₀ * eigMat G v j₀ := by rw [← hu, ← hv]
  have hj₀_sq : ∀ v : V,
      eigMat G v j₀ ^ 2 = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
    intro v; have hcv := congrFun hc v; simp only [Pi.smul_apply, smul_eq_mul] at hcv
    rw [hcv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), eq_one_div_of_mul_eq_one_left hc_sq]; ring
  exact ⟨j₀, hj₀, hother_lt, hprod_pos, hj₀_sq⟩

private lemma degree_completeBipartite_inl {n₁ n₂ : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj] (i : Fin n₁) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (.inl i) = n₂ := by
  let K := completeBipartiteGraph (Fin n₁) (Fin n₂)
  have heq : K.neighborFinset (.inl i) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; rcases x with i' | j' <;> simp [K]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private lemma degree_completeBipartite_inr {n₁ n₂ : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj] (j : Fin n₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).degree (.inr j) = n₁ := by
  let K := completeBipartiteGraph (Fin n₁) (Fin n₂)
  have heq : K.neighborFinset (.inr j) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; rcases x with i' | j' <;> simp [K]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

end SpectralHelpers

/-! ### 1. Quadratic Diagonal Lower Bound and Complete Bipartite Characterization (Theorem 3.7) -/

section Theorem37AndCorollary32

variable {V : Type*} [Fintype V]

/-- Quadratic diagonal lower bound:
$\mathcal{RE}_G(v) \ge \frac{1}{d_v} \sum_{u \sim v} \frac{1}{d_u}$. -/
theorem randicVertexEnergy_ge_sq_diag [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) ≤
      randicVertexEnergy G v := by
  rw [← randicMatrix_sq_diag_eq G v, randicMatrix_pow_diag_eq_sum_eigMat G 2 v,
    randicVertexEnergy_eq_sum_eigMat G v]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (eigVal_sq_le_abs G j) (sq_nonneg _)

private lemma randicMatrix_completeBipartite_pow_three {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let K := completeBipartiteGraph (Fin n₁) (Fin n₂)
    have : DecidableRel K.Adj := Classical.decRel K.Adj
    (randicMatrix K) ^ 3 = randicMatrix K := by
  intro K _
  have h1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < n₂ := Nat.cast_pos.mpr (by omega)
  have hp : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := mul_pos h1 h2
  have hdeg_inl : ∀ i : Fin n₁, (K.degree (.inl i) : ℝ) = n₂ := fun i ↦ by
    exact_mod_cast degree_completeBipartite_inl i
  have hdeg_inr : ∀ j : Fin n₂, (K.degree (.inr j) : ℝ) = n₁ := fun j ↦ by
    exact_mod_cast degree_completeBipartite_inr j
  have hR_inl_inr : ∀ (i : Fin n₁) (j : Fin n₂),
      randicMatrix K (.inl i) (.inr j) = 1 / Real.sqrt ((n₁ : ℝ) * n₂) := fun i j ↦ by
    rw [randicMatrix_apply_of_adj K (by simp [K]), hdeg_inl i, hdeg_inr j, mul_comm]
  have hR_inr_inl : ∀ (j : Fin n₂) (i : Fin n₁),
      randicMatrix K (.inr j) (.inl i) = 1 / Real.sqrt ((n₁ : ℝ) * n₂) := fun j i ↦ by
    rw [randicMatrix_apply_of_adj K (by simp [K]), hdeg_inr j, hdeg_inl i]
  have hsq12 : Real.sqrt ((n₁ : ℝ) * n₂) ^ 2 = (n₁ : ℝ) * n₂ := Real.sq_sqrt hp.le
  have hsq21 : Real.sqrt ((n₂ : ℝ) * n₁) ^ 2 = (n₂ : ℝ) * n₁ :=
    Real.sq_sqrt (mul_nonneg h2.le h1.le)
  have hR2 :
      ∀ x y : Fin n₁ ⊕ Fin n₂,
        ((randicMatrix K) ^ 2) x y =
          match x, y with
          | .inl _, .inl _ => 1 / (n₁ : ℝ)
          | .inr _, .inr _ => 1 / (n₂ : ℝ)
          | _, _ => 0 := by
    intro x y; rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
    · have hleft : ∑ i : Fin n₁, randicMatrix K (.inl i₁) (.inl i) *
          randicMatrix K (.inl i) (.inl i₂) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [randicMatrix_apply, K]
      have hright : ∑ j : Fin n₂, randicMatrix K (.inl i₁) (.inr j) *
          randicMatrix K (.inr j) (.inl i₂) = 1 / (n₁ : ℝ) := by
        simp only [hR_inl_inr, hR_inr_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [(Real.sqrt_pos.mpr hp).ne', h1.ne', h2.ne']; nlinarith [hsq12, hsq21]
      rw [hleft, hright, zero_add]
    · simp [randicMatrix_apply, K]
    · simp [randicMatrix_apply, K]
    · have hleft : ∑ i : Fin n₁, randicMatrix K (.inr j₁) (.inl i) *
          randicMatrix K (.inl i) (.inr j₂) = 1 / (n₂ : ℝ) := by
        simp only [hR_inr_inl, hR_inl_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [(Real.sqrt_pos.mpr hp).ne', h1.ne', h2.ne']; nlinarith [hsq12, hsq21]
      have hright : ∑ j : Fin n₂, randicMatrix K (.inr j₁) (.inr j) *
          randicMatrix K (.inr j) (.inr j₂) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [randicMatrix_apply, K]
      rw [hleft, hright, add_zero]
  ext x y; rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
  · simp [hR2, randicMatrix_apply, K]
  · have hleft : ∑ i : Fin n₁, ((randicMatrix K) ^ 2) (.inl i₁) (.inl i) *
        randicMatrix K (.inl i) (.inr j₂) = 1 / Real.sqrt ((n₁ : ℝ) * n₂) := by
      simp only [hR2, hR_inl_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [h1.ne', (Real.sqrt_pos.mpr hp).ne']
    have hright : ∑ j : Fin n₂, ((randicMatrix K) ^ 2) (.inl i₁) (.inr j) *
        randicMatrix K (.inr j) (.inr j₂) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hR2]
    rw [hleft, hright, add_zero, hR_inl_inr]
  · have hleft : ∑ i : Fin n₁, ((randicMatrix K) ^ 2) (.inr j₁) (.inl i) *
        randicMatrix K (.inl i) (.inl i₂) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hR2]
    have hright : ∑ j : Fin n₂, ((randicMatrix K) ^ 2) (.inr j₁) (.inr j) *
        randicMatrix K (.inr j) (.inl i₂) = 1 / Real.sqrt ((n₁ : ℝ) * n₂) := by
      simp only [hR2, hR_inr_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [h2.ne', (Real.sqrt_pos.mpr hp).ne']
    rw [hleft, hright, zero_add, hR_inr_inl]
  · simp [hR2, randicMatrix_apply, K]

private lemma randicVertexEnergy_completeBipartite_eq_sq_diag {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let K := completeBipartiteGraph (Fin n₁) (Fin n₂)
    have : DecidableRel K.Adj := Classical.decRel K.Adj
    ∀ w : Fin n₁ ⊕ Fin n₂,
      randicVertexEnergy K w =
        (1 / (K.degree w : ℝ)) * ∑ u ∈ K.neighborFinset w, (1 / (K.degree u : ℝ)) := by
  intro K _ w
  have hp_ann :
      Polynomial.aeval (randicMatrix K) (Polynomial.X ^ 3 - Polynomial.X : ℝ[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X,
      randicMatrix_completeBipartite_pow_three hn₁ hn₂, sub_self]
  have habs := absRandicMatrix_eq_of_annihilating_poly K ({-1, 0, 1} : Finset ℝ)
    (Polynomial.X ^ 3 - Polynomial.X : ℝ[X]) hp_ann
    (fun x hx ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at hx
      have hfac : x * (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h01 | h2
      · rcases mul_eq_zero.mp h01 with rfl | h1
        · simp
        · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2])
    (Polynomial.X ^ 2 : ℝ[X])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
  rw [randicVertexEnergy_def, habs]
  simp only [map_pow, Polynomial.aeval_X, randicMatrix_sq_diag_eq]

private lemma sq_diag_iso_invariant {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) =
      (1 / (H.degree (e v) : ℝ)) * ∑ w ∈ H.neighborFinset (e v), (1 / (H.degree w : ℝ)) := by
  classical
  rw [e.degree_eq v]
  congr 1
  refine Finset.sum_nbij (fun u ↦ e u) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ (fun u _ ↦ by
    rw [e.degree_eq u])
  · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact e.map_rel_iff.mpr hu
  · intro w hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact e.map_rel_iff.mp (by simpa [e.apply_symm_apply w] using hw)

/-- On a connected graph `G` with $n \ge 2$ vertices, equality holds in the quadratic diagonal
lower bound for all vertices `v` if and only if $G \cong K_{n_1, n_2}$ ($n_1, n_2 \ge 1$). -/
theorem randicVertexEnergy_eq_sq_diag_iff [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (∀ v : V, randicVertexEnergy G v =
      (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) ↔
    ∃ (n₁ n₂ : ℕ), 1 ≤ n₁ ∧ 1 ≤ n₂ ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)) := by
  constructor
  · intro hall
    have hsum_zero : ∑ j : V, (|eigVal G j| - eigVal G j ^ 2) = 0 := by
      have hsum_v : ∑ v : V, (randicVertexEnergy G v - ((randicMatrix G) ^ 2) v v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [hall v, randicMatrix_sq_diag_eq G v, sub_self]
      have hexp :
          (∑ v : V, (randicVertexEnergy G v - ((randicMatrix G) ^ 2) v v)) =
            ∑ j : V, (|eigVal G j| - eigVal G j ^ 2) := by
        simp_rw [randicVertexEnergy_eq_sum_eigMat G, randicMatrix_pow_diag_eq_sum_eigMat G 2,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfac :
            (∑ v : V, (eigMat G v j ^ 2 * |eigVal G j| - eigMat G v j ^ 2 * eigVal G j ^ 2)) =
              (∑ v : V, eigMat G v j ^ 2) * (|eigVal G j| - eigVal G j ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hfac, eigMat_col_sq_sum G j, one_mul]
      linarith
    have hunit : ∀ j : V, eigVal G j = -1 ∨ eigVal G j = 0 ∨ eigVal G j = 1 := by
      intro j
      have hj0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (eigVal_sq_le_abs G i)).mp
          hsum_zero j (Finset.mem_univ j)
      have habs_sq : |eigVal G j| = eigVal G j ^ 2 := sub_eq_zero.mp hj0
      have hfac : |eigVal G j| * (|eigVal G j| - 1) = 0 := by
        have hsq : |eigVal G j| ^ 2 = eigVal G j ^ 2 := sq_abs (eigVal G j); linarith
      rcases mul_eq_zero.mp hfac with ha0 | ha1
      · exact Or.inr (Or.inl (abs_eq_zero.mp ha0))
      · rcases (abs_eq (zero_le_one' ℝ)).mp (sub_eq_zero.mp ha1) with h1 | hm1
        · exact Or.inr (Or.inr h1)
        · exact Or.inl hm1
    obtain ⟨j₀, hj₀, hother_lt, hx_prod_pos, _⟩ := exists_principal_eigIndex hconn hcard
    have hother_le0 : ∀ j : V, j ≠ j₀ → eigVal G j = -1 ∨ eigVal G j = 0 := fun j hj ↦
      (hunit j).elim Or.inl fun h ↦ h.elim Or.inr fun h1 ↦ False.elim ((hother_lt j hj).ne h1)
    have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, eigVal G j = -1 := by
      have htr := sum_eigVal_eq_zero G
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀] at htr; linarith
    obtain ⟨j₁, hj₁_mem, hj₁⟩ : ∃ j₁ ∈ Finset.univ.erase j₀, eigVal G j₁ = -1 := by
      by_contra! hall0
      have hz : ∑ j ∈ Finset.univ.erase j₀, eigVal G j = 0 := Finset.sum_eq_zero fun j hj ↦
        (hother_le0 j (Finset.mem_erase.mp hj).1).resolve_left (hall0 j hj)
      linarith
    have hj₁_ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁_mem).1
    have hrest_zero : ∀ j : V, j ≠ j₀ → j ≠ j₁ → eigVal G j = 0 := by
      intro j hj0 hj1
      have hmem2 : j ∈ (Finset.univ.erase j₀).erase j₁ :=
        Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
      have hsum2 : ∑ i ∈ (Finset.univ.erase j₀).erase j₁, eigVal G i = 0 := by
        rw [← Finset.add_sum_erase _ _ hj₁_mem, hj₁] at hsum_erase; linarith
      exact (Finset.sum_eq_zero_iff_of_nonpos fun i hi ↦ by
        rcases hother_le0 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1 with hm1 | h0 <;>
          linarith).mp hsum2 j hmem2
    let x : V → ℝ := fun v ↦ eigMat G v j₀
    let y : V → ℝ := fun v ↦ eigMat G v j₁
    have hR_rank2 : ∀ u v : V, randicMatrix G u v = x u * x v - y u * y v := by
      intro u v
      rw [randicMatrix_entry_eq_sum_eigMat G u v,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ hj₁_mem]
      have hrem :
          ∑ j ∈ (Finset.univ.erase j₀).erase j₁, eigMat G u j * eigVal G j * eigMat G v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hrest_zero j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
            (Finset.mem_erase.mp hj).1]; ring
      rw [hrem, hj₀, hj₁]; dsimp [x, y]; ring
    have hy_sq : ∀ v : V, y v ^ 2 = x v ^ 2 := fun v ↦ by
      have h0 := hR_rank2 v v; rw [randicMatrix_apply_self] at h0; linarith
    let A : Finset V := Finset.univ.filter (fun v ↦ y v = x v)
    let B : Finset V := Finset.univ.filter (fun v ↦ y v = -x v)
    have hAB_or : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
      rcases mul_eq_zero.mp (by linarith [hy_sq v] : (y v - x v) * (y v + x v) = 0) with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, sub_eq_zero.mp h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, eq_neg_of_add_eq_zero_left h2⟩)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      have hx0 : x v = 0 := by
        linarith [(Finset.mem_filter.mp hvA).2, (Finset.mem_filter.mp hvB).2]
      have hpos : 0 < x v * x v := hx_prod_pos v v
      rw [hx0, mul_zero] at hpos; linarith
    have horth : ∑ v : V, x v * y v = 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hj₁_ne.symm,
        ↓reduceIte] using congrFun (congrFun (eigMat_transpose_mul G) j₀) j₁
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hpos_sum : 0 < ∑ v : V, x v * x v :=
      Finset.sum_pos (fun v _ ↦ hx_prod_pos v v) Finset.univ_nonempty
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hA0
      have hallB : ∀ v : V, y v = -x v := fun v ↦
        (hAB_or v).elim (fun h ↦ by simp [hA0] at h) (fun h ↦ (Finset.mem_filter.mp h).2)
      have heq : ∑ v : V, x v * y v = - ∑ v : V, x v * x v := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hallB v]; ring
      linarith
    have hB_ne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hB0
      have hallA : ∀ v : V, y v = x v := fun v ↦
        (hAB_or v).elim (fun h ↦ (Finset.mem_filter.mp h).2) (fun h ↦ by simp [hB0] at h)
      have heq : ∑ v : V, x v * y v = ∑ v : V, x v * x v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hallA v]
      linarith
    have hR0_not_adj : ∀ {u v : V}, randicMatrix G u v = 0 → ¬ G.Adj u v := by
      intro u v hR0 hadj; rw [randicMatrix_apply_of_adj G hadj] at hR0
      have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hadj)
      have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_adj G hadj.symm)
      linarith [show 0 < 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) by positivity]
    have hRpos_adj : ∀ {u v : V}, 0 < randicMatrix G u v → G.Adj u v := fun hRpos ↦ by
      by_contra hnot; simp [randicMatrix_apply, hnot] at hRpos
    have hadj_iff : ∀ u v : V, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
      intro u v
      rcases hAB_or u with huA | huB <;> rcases hAB_or v with hvA | hvB
      · have hR0 : randicMatrix G u v = 0 := by
          rw [hR_rank2, (Finset.mem_filter.mp huA).2, (Finset.mem_filter.mp hvA).2, sub_self]
        refine ⟨fun h ↦ False.elim (hR0_not_adj hR0 h), fun h ↦ ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (Finset.disjoint_left.mp hAB_disj hvA h2)
        · exact False.elim (Finset.disjoint_left.mp hAB_disj huA h1)
      · have hRpos : 0 < randicMatrix G u v := by
          rw [hR_rank2, (Finset.mem_filter.mp huA).2, (Finset.mem_filter.mp hvB).2]
          linarith [hx_prod_pos u v]
        exact ⟨fun _ ↦ Or.inl ⟨huA, hvB⟩, fun _ ↦ hRpos_adj hRpos⟩
      · have hRpos : 0 < randicMatrix G u v := by
          rw [hR_rank2, (Finset.mem_filter.mp huB).2, (Finset.mem_filter.mp hvA).2]
          linarith [hx_prod_pos u v]
        exact ⟨fun _ ↦ Or.inr ⟨huB, hvA⟩, fun _ ↦ hRpos_adj hRpos⟩
      · have hR0 : randicMatrix G u v = 0 := by
          rw [hR_rank2, (Finset.mem_filter.mp huB).2, (Finset.mem_filter.mp hvB).2]; ring
        refine ⟨fun h ↦ False.elim (hR0_not_adj hR0 h), fun h ↦ ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (Finset.disjoint_right.mp hAB_disj huB h1)
        · exact False.elim (Finset.disjoint_right.mp hAB_disj hvB h2)
    let eA : A ≃ Fin A.card := A.equivFin; let eB : B ≃ Fin B.card := B.equivFin
    refine ⟨A.card, B.card, Finset.card_pos.mpr hA_ne, Finset.card_pos.mpr hB_ne, ⟨?_⟩⟩
    exact
      { toFun := fun v ↦
          if hv : v ∈ A then Sum.inl (eA ⟨v, hv⟩)
          else Sum.inr (eB ⟨v, (hAB_or v).resolve_left hv⟩)
        invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
        left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
        right_inv := fun x ↦ by
          rcases x with i | j
          · simp
          · simp [Finset.disjoint_right.mp hAB_disj (eB.symm j).2]
        map_rel_iff' := by
          intro u v; rw [hadj_iff]
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · simp [hu, hv, Finset.disjoint_left.mp hAB_disj hu,
              Finset.disjoint_left.mp hAB_disj hv]
          · simp [hu, hv, (hAB_or v).resolve_left hv]
          · simp [hu, hv, (hAB_or u).resolve_left hu]
          · simp [hu, hv, (hAB_or u).resolve_left hu, (hAB_or v).resolve_left hv] }
  · rintro ⟨n₁, n₂, hn₁, hn₂, ⟨e⟩⟩ v; classical
    have hK := randicVertexEnergy_completeBipartite_eq_sq_diag hn₁ hn₂ (e v)
    rw [← Iso.randicVertexEnergy_eq e v, sq_diag_iso_invariant e v]; convert hK

private noncomputable def p5R0 (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 1 | 1, 0 | 3, 4 | 4, 3 => a
  | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1 / 2
  | _, _ => 0

private noncomputable def p5R2 (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 2, 2 | 4, 4 => 1 / 2
  | 0, 2 | 2, 0 | 2, 4 | 4, 2 => a / 2
  | 1, 1 | 3, 3 => 3 / 4
  | 1, 3 | 3, 1 => 1 / 4
  | _, _ => 0

private noncomputable def p5B (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 1 | 0, 3 | 1, 0 | 1, 4 | 3, 0 | 3, 4 | 4, 1 | 4, 3 => a / 2
  | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1 / 2
  | _, _ => 0

private lemma p5R0_sq {a : ℝ} (ha : a ^ 2 = 1 / 2) : p5R0 a ^ 2 = p5R2 a := by
  ext i j
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_five, p5R0, p5R2, Matrix.of_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp <;> nlinarith [ha]

private lemma p5B_eq {a : ℝ} (ha : a ^ 2 = 1 / 2) :
    ((2 : ℝ) • p5R2 a - 1) * p5R0 a = p5B a := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_five, p5R0, p5R2, p5B, Matrix.of_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [Fin.ext_iff] <;> nlinarith [ha]

private lemma p5R2_mul_p5B {a : ℝ} (ha : a ^ 2 = 1 / 2) : p5R2 a * p5B a = p5B a := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five, p5R2, p5B, Matrix.of_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp <;> nlinarith [ha]

/-- Per-vertex equality observation at the midpoint of $P_5$: `P5` is connected on five
vertices and is not isomorphic to any complete bipartite graph $K_{n_1, n_2}$, yet its center
vertex `2` achieves equality
$\mathcal{RE}_{P_5}(2) = \frac{1}{d_2} \sum_{u \sim 2} \frac{1}{d_u} = \frac{1}{2}$. -/
theorem pathFive_mid_counterexample_thm37 :
    let P5 : SimpleGraph (Fin 5) := SimpleGraph.pathGraph 5
    P5.Connected ∧
      2 ≤ Fintype.card (Fin 5) ∧
      randicVertexEnergy P5 2 = 1 / 2 ∧
      ((1 / (P5.degree 2 : ℝ)) * ∑ u ∈ P5.neighborFinset 2, (1 / (P5.degree u : ℝ))) = 1 / 2 ∧
      ¬ ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧
        Nonempty (P5 ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)) := by
  intro P5
  have hnbr2 : P5.neighborFinset 2 = {1, 3} := by
    ext x; fin_cases x <;> simp [P5, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  have hd_fn (u : Fin 5) (S : Finset (Fin 5))
      (h : ∀ x : Fin 5, P5.Adj u x ↔ x ∈ S) : P5.degree u = S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simpa [SimpleGraph.mem_neighborFinset] using h x
  have hd0 : P5.degree 0 = 1 :=
    hd_fn 0 {1} (fun x ↦ by fin_cases x <;> simp [P5, SimpleGraph.pathGraph_adj])
  have hd1 : P5.degree 1 = 2 :=
    hd_fn 1 {0, 2} (fun x ↦ by fin_cases x <;> simp [P5, SimpleGraph.pathGraph_adj])
  have hd2 : P5.degree 2 = 2 :=
    hd_fn 2 {1, 3} (fun x ↦ by fin_cases x <;> simp [P5, SimpleGraph.pathGraph_adj])
  have hd3 : P5.degree 3 = 2 :=
    hd_fn 3 {2, 4} (fun x ↦ by fin_cases x <;> simp [P5, SimpleGraph.pathGraph_adj])
  have hd4 : P5.degree 4 = 1 :=
    hd_fn 4 {3} (fun x ↦ by fin_cases x <;> simp [P5, SimpleGraph.pathGraph_adj])
  have hdeg_le2 : ∀ v : Fin 5, P5.degree v ≤ 2 := fun v ↦ by
    fin_cases v <;> simp [hd0, hd1, hd2, hd3, hd4]
  have hsq_mid :
      (1 / (P5.degree 2 : ℝ)) * ∑ u ∈ P5.neighborFinset 2, (1 / (P5.degree u : ℝ)) = 1 / 2 := by
    rw [hnbr2, Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), hd1, hd2, hd3]; norm_num
  have hE_mid : randicVertexEnergy P5 2 = 1 / 2 := by
    let a : ℝ := 1 / Real.sqrt 2
    have ha_sq : a ^ 2 = 1 / 2 := by
      simp [a, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hR : randicMatrix P5 = p5R0 a := by
      ext i j
      rw [randicMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [P5, p5R0, SimpleGraph.pathGraph_adj, hd0, hd1, hd2, hd3, hd4] <;>
        simp [a, SimpleGraph.randicWeight_def]
    have hR2 : (randicMatrix P5) ^ 2 = p5R2 a := by rw [hR, p5R0_sq ha_sq]
    have hB : ((2 : ℝ) • (randicMatrix P5) ^ 2 - 1) * randicMatrix P5 = p5B a := by
      rw [hR2, hR, p5B_eq ha_sq]
    have hR2B : p5R2 a * p5B a = p5B a := p5R2_mul_p5B ha_sq
    let p : ℝ[X] :=
      (Polynomial.X ^ 2 - 1) * (Polynomial.C 2 * Polynomial.X ^ 2 - 1) * Polynomial.X
    have hp_ann : Polynomial.aeval (randicMatrix P5) p = 0 := by
      simp only [p, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [mul_assoc, hB, hR2, sub_mul, one_mul, hR2B, sub_self]
    let s : Finset ℝ := {0, 1, -1, a, -a}
    have hp_roots : ∀ x : ℝ, p.eval x = 0 → x ∈ s := by
      intro x hx
      simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hx
      rcases mul_eq_zero.mp hx with h12 | hx0
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rcases mul_eq_zero.mp (by linarith : (x - 1) * (x + 1) = 0) with hx1 | hx2
          · have : x = 1 := by linarith
            simp [s, this]
          · have : x = -1 := by linarith
            simp [s, this]
        · rcases mul_eq_zero.mp (by linarith [ha_sq] : (x - a) * (x + a) = 0) with hx1 | hx2
          · have : x = a := by linarith
            simp [s, this]
          · have : x = -a := by linarith
            simp [s, this]
      · simp [s, hx0]
    let q : ℝ[X] :=
      Polynomial.C (2 - 2 * Real.sqrt 2) * Polynomial.X ^ 4 +
        Polynomial.C (2 * Real.sqrt 2 - 1) * Polynomial.X ^ 2
    have hq_eval : ∀ x ∈ s, |x| = q.eval x := by
      intro x hx
      have ha_pos : 0 < a := by positivity
      have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have ha4 : a ^ 4 = 1 / 4 := by
        rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha_sq]; norm_num
      have hqa : a = q.eval a := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, ha_sq, ha4]
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        dsimp [a]; field_simp [hsqrt_ne]; nlinarith [hsqrt2]
      have hq_even : q.eval (-a) = q.eval a := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num [q]
      · norm_num [q]
      · norm_num [q]
      · rw [abs_of_pos ha_pos, ← hqa]
      · rw [abs_of_neg (neg_neg_iff_pos.mpr ha_pos), neg_neg, hq_even, ← hqa]
    have habs := absRandicMatrix_eq_of_annihilating_poly P5 s p hp_ann hp_roots q hq_eval
    have hpow4 : (randicMatrix P5) ^ 4 = p5R2 a * p5R2 a := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hR2]
    have hR4_22 : ((randicMatrix P5) ^ 4) 2 2 = 1 / 2 := by
      rw [hpow4, Matrix.mul_apply, Fin.sum_univ_five]
      simp [p5R2]
      nlinarith [ha_sq]
    have hR2_22 : ((randicMatrix P5) ^ 2) 2 2 = 1 / 2 := by rw [hR2]; simp [p5R2]
    rw [randicVertexEnergy_def, habs]
    simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hR4_22, hR2_22]
    ring
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), by decide, hE_mid, hsq_mid, ?_⟩
  rintro ⟨n₁, n₂, hn₁, hn₂, ⟨e⟩⟩
  classical
  have hcard : 5 = n₁ + n₂ := by
    have hc := Fintype.card_congr e.toEquiv
    simpa [Fintype.card_fin, Fintype.card_sum] using hc
  rcases (by omega : 3 ≤ n₁ ∨ 3 ≤ n₂) with hn | hn
  · let w := e.symm (Sum.inr ⟨0, by omega⟩)
    have hdeg : P5.degree w = n₁ := by simp [w, degree_completeBipartite_inr]
    exact absurd hdeg (by have := hdeg_le2 w; omega)
  · let w := e.symm (Sum.inl ⟨0, by omega⟩)
    have hdeg : P5.degree w = n₂ := by simp [w, degree_completeBipartite_inl]
    exact absurd hdeg (by have := hdeg_le2 w; omega)

/-! ### 2. Minimum Vertex Randić Energy Among Connected Graphs (Corollary 3.2) -/

/-- Minimum vertex Randić energy lower bound: $\mathcal{RE}_G(v) \ge \frac{1}{n - 1}$ for every
vertex `v` of a connected graph `G` with $n \ge 2$ vertices. -/
theorem one_div_card_sub_one_le_randicVertexEnergy [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 / ((Fintype.card V : ℝ) - 1) ≤ randicVertexEnergy G v := by
  have hn_sub : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hdv_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
  have hsum_ge :
      (G.degree v : ℝ) * (1 / ((Fintype.card V : ℝ) - 1)) ≤
        ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
    rw [← nsmul_eq_mul, ← G.card_neighborFinset_eq_degree, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hadj.symm)
    have hdu_le : (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have hcast : (G.degree u : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast G.degree_lt_card_verts u
      linarith
    exact one_div_le_one_div_of_le hdu_pos hdu_le
  have hquad :
      1 / ((Fintype.card V : ℝ) - 1) ≤
        (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
    calc
      1 / ((Fintype.card V : ℝ) - 1)
          = (1 / (G.degree v : ℝ)) * ((G.degree v : ℝ) * (1 / ((Fintype.card V : ℝ) - 1))) := by
            field_simp [hdv_pos.ne']
      _ ≤ (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  exact hquad.trans (randicVertexEnergy_ge_sq_diag G v)

/-- Attainment of the minimum connected vertex Randić energy at star leaves:
$\mathcal{RE}_{S_n}(v) = \frac{1}{n - 1}$ for $n \ge 2$ and any leaf `v ≠ 0` of
`SimpleGraph.starGraph ⟨0, _⟩`. -/
theorem randicVertexEnergy_starGraph_leaf_eq_min {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (hv : v ≠ ⟨0, by omega⟩) :
    randicVertexEnergy (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) v =
      1 / ((n : ℝ) - 1) := by
  classical
  let c : Fin n := ⟨0, by omega⟩
  let e : SimpleGraph.starGraph c ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) :=
    { toFun := fun u ↦
        if hu : u = c then Sum.inl ⟨0, Nat.zero_lt_one⟩
        else Sum.inr ⟨u.val - 1, by have : u.val ≠ 0 := fun h0 ↦ hu (Fin.ext h0); omega⟩
      invFun := Sum.elim (fun _ ↦ c) (fun j ↦ ⟨j.val + 1, by omega⟩)
      left_inv := fun u ↦ by
        by_cases hu : u = c
        · simp [hu]
        · have hne0 : u.val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
          ext; simp [hu, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne0)]
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i; simp
        · have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun h ↦ by
            have := congrArg Fin.val h; dsimp [c] at this; omega
          simp [hne]
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.starGraph_adj]
        by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb, eq_comm] }
  let K := completeBipartiteGraph (Fin 1) (Fin (n - 1))
  let w : Fin 1 ⊕ Fin (n - 1) :=
    Sum.inr ⟨v.val - 1, by have : v.val ≠ 0 := fun h0 ↦ hv (Fin.ext h0); omega⟩
  have hev : e v = w := by simp [e, hv, c, w]
  have hw_nbr : K.neighborFinset w = {Sum.inl ⟨0, Nat.zero_lt_one⟩} := by
    ext x; rcases x with i | j <;> [fin_cases i; skip] <;> simp [K, w]
  have hdeg_w : K.degree w = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hw_nbr, Finset.card_singleton]
  have hdeg_center : (K.degree (.inl ⟨0, Nat.zero_lt_one⟩) : ℝ) = (n : ℝ) - 1 := by
    rw [degree_completeBipartite_inl, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hIso := Iso.randicVertexEnergy_eq e v; rw [hev] at hIso
  rw [← hIso,
    randicVertexEnergy_completeBipartite_eq_sq_diag (Nat.le_refl 1) (by omega : 1 ≤ n - 1) w,
    hw_nbr, hdeg_w, Finset.sum_singleton, hdeg_center]; norm_num

end Theorem37AndCorollary32

/-! ### 3. Hölder-Type Lower Bound and Adjacent-Vertex Product Bound (Theorems 3.8–3.9) -/

section Theorems38And39

variable {V : Type*} [Fintype V]

/-- Hölder-type lower bound: $\mathcal{RE}_G(v) \ge ((R^2)_{vv})^{3/2} / ((R^4)_{vv})^{1/2}$
on a connected graph `G` with at least two vertices. -/
theorem randicVertexEnergy_ge_holder_bound [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) ^ ((3 : ℝ) / 2) /
      (∑ w : V, (1 / ((G.degree v : ℝ) * G.degree w)) *
        (∑ k ∈ G.neighborFinset v ∩ G.neighborFinset w, (1 / (G.degree k : ℝ))) ^ 2) ^
        ((1 : ℝ) / 2) ≤
      randicVertexEnergy G v := by
  let S2 : ℝ := (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))
  let S4 : ℝ := ∑ w : V, (1 / ((G.degree v : ℝ) * G.degree w)) *
    (∑ k ∈ G.neighborFinset v ∩ G.neighborFinset w, (1 / (G.degree k : ℝ))) ^ 2
  have hS2_eq : S2 = ∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 2 := by
    rw [show S2 = ((randicMatrix G) ^ 2) v v from (randicMatrix_sq_diag_eq G v).symm,
      randicMatrix_pow_diag_eq_sum_eigMat G 2 v]
  have hS4_eq : S4 = ∑ j : V, eigMat G v j ^ 2 * eigVal G j ^ 4 := by
    rw [show S4 = ((randicMatrix G) ^ 4) v v from (randicMatrix_pow_four_diag_eq G v).symm,
      randicMatrix_pow_diag_eq_sum_eigMat G 4 v]
  have hS2_nn : 0 ≤ S2 := by
    rw [hS2_eq]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlam4_nn : ∀ j : V, 0 ≤ eigVal G j ^ 4 := fun j ↦ by
    rw [show eigVal G j ^ 4 = (eigVal G j ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hS4_pos : 0 < S4 := by
    rw [hS4_eq]; obtain ⟨j₀, hj₀, _, hprod_pos, _⟩ := exists_principal_eigIndex hconn hcard
    have hterm_pos : 0 < eigMat G v j₀ ^ 2 * eigVal G j₀ ^ 4 := by
      rw [hj₀, one_pow, mul_one, sq]; exact hprod_pos v v
    have hle_sum := Finset.single_le_sum (f := fun j : V ↦ eigMat G v j ^ 2 * eigVal G j ^ 4)
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (hlam4_nn j)) (Finset.mem_univ j₀)
    linarith
  have hpq : Real.HolderConjugate 3 ((3 : ℝ) / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let f : V → ℝ := fun j ↦ (eigMat G v j ^ 2 * eigVal G j ^ 4) ^ ((1 : ℝ) / 3)
  let g : V → ℝ := fun j ↦ (eigMat G v j ^ 2 * |eigVal G j|) ^ ((2 : ℝ) / 3)
  have hf_nn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ f j := fun j _ ↦
    Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (hlam4_nn j)) _
  have hg_nn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ g j := fun j _ ↦
    Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq hf_nn hg_nn
  have hprod : ∑ j : V, f j * g j = S2 := by
    rw [hS2_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hy2 : 0 ≤ eigMat G v j ^ 2 := sq_nonneg _; have ha : 0 ≤ |eigVal G j| := abs_nonneg _
    have hlam4 : eigVal G j ^ 4 = |eigVal G j| ^ 4 := by
      rw [show eigVal G j ^ 4 = (eigVal G j ^ 2) ^ 2 by ring, ← sq_abs (eigVal G j)]; ring
    have ha4 : (|eigVal G j| ^ 4) ^ ((1 : ℝ) / 3) = |eigVal G j| ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast |eigVal G j| 4, ← Real.rpow_mul ha]; norm_num
    dsimp [f, g]; rw [hlam4, Real.mul_rpow hy2 (pow_nonneg ha 4), Real.mul_rpow hy2 ha, ha4]
    have hrearr :
        (eigMat G v j ^ 2) ^ ((1 : ℝ) / 3) * |eigVal G j| ^ ((4 : ℝ) / 3) *
          ((eigMat G v j ^ 2) ^ ((2 : ℝ) / 3) * |eigVal G j| ^ ((2 : ℝ) / 3)) =
        ((eigMat G v j ^ 2) ^ ((1 : ℝ) / 3) * (eigMat G v j ^ 2) ^ ((2 : ℝ) / 3)) *
          (|eigVal G j| ^ ((4 : ℝ) / 3) * |eigVal G j| ^ ((2 : ℝ) / 3)) := by ring
    rw [hrearr, ← Real.rpow_add' hy2 (by norm_num), ← Real.rpow_add' ha (by norm_num)]
    norm_num [sq_abs]
  have hf_pow : ∑ j : V, f j ^ (3 : ℝ) = S4 := by
    rw [hS4_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [f]; rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (hlam4_nn j))]; norm_num
  have hg_pow : ∑ j : V, g j ^ ((3 : ℝ) / 2) = randicVertexEnergy G v := by
    rw [randicVertexEnergy_eq_sum_eigMat]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [g]; rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (abs_nonneg _))]; norm_num
  rw [hprod, hf_pow, hg_pow] at hholder
  have hpow32 := Real.rpow_le_rpow hS2_nn hholder (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hrhs_simp :
      (S4 ^ (1 / (3 : ℝ)) * randicVertexEnergy G v ^ (1 / ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 2) =
        S4 ^ ((1 : ℝ) / 2) * randicVertexEnergy G v := by
    rw [Real.mul_rpow (Real.rpow_nonneg hS4_pos.le _)
      (Real.rpow_nonneg (randicVertexEnergy_nonneg G v) _),
      ← Real.rpow_mul hS4_pos.le, ← Real.rpow_mul (randicVertexEnergy_nonneg G v)]; norm_num
  rw [hrhs_simp] at hpow32
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hS4_pos _)).mpr
    (by linarith [mul_comm (S4 ^ ((1 : ℝ) / 2)) (randicVertexEnergy G v)])

/-- Product lower bound for adjacent vertices:
$\mathcal{RE}_G(u)\,\mathcal{RE}_G(v) \ge \frac{1}{d_u d_v}$ whenever `u` and `v` are
adjacent. -/
theorem mul_randicVertexEnergy_ge_of_adj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    1 / ((G.degree u : ℝ) * G.degree v) ≤ randicVertexEnergy G u * randicVertexEnergy G v := by
  let sgn : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
  have hsgn_abs : ∀ x : ℝ, sgn x * |x| = x := fun x ↦ by
    dsimp [sgn]; split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · push Not at hx; rw [abs_of_neg hx]; ring
  have hsgn_sq : ∀ x : ℝ, sgn x ^ 2 = 1 := fun x ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun k : V ↦ eigMat G u k * Real.sqrt |eigVal G k|)
    (fun k : V ↦ sgn (eigVal G k) * eigMat G v k * Real.sqrt |eigVal G k|)
  have hlhs :
      (∑ k : V, (eigMat G u k * Real.sqrt |eigVal G k|) *
        (sgn (eigVal G k) * eigMat G v k * Real.sqrt |eigVal G k|)) =
        randicMatrix G u v := by
    rw [randicMatrix_entry_eq_sum_eigMat G u v]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : Real.sqrt |eigVal G k| * Real.sqrt |eigVal G k| = |eigVal G k| :=
      Real.mul_self_sqrt (abs_nonneg _)
    calc
      (eigMat G u k * Real.sqrt |eigVal G k|) *
          (sgn (eigVal G k) * eigMat G v k * Real.sqrt |eigVal G k|)
          = eigMat G u k * eigMat G v k *
              (sgn (eigVal G k) * (Real.sqrt |eigVal G k| * Real.sqrt |eigVal G k|)) := by ring
      _ = eigMat G u k * eigMat G v k * (sgn (eigVal G k) * |eigVal G k|) := by rw [hsq]
      _ = eigMat G u k * eigVal G k * eigMat G v k := by rw [hsgn_abs]; ring
  have hsum1 : ∑ k : V, (eigMat G u k * Real.sqrt |eigVal G k|) ^ 2 = randicVertexEnergy G u := by
    rw [randicVertexEnergy_eq_sum_eigMat]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hsum2 :
      ∑ k : V, (sgn (eigVal G k) * eigMat G v k * Real.sqrt |eigVal G k|) ^ 2 =
        randicVertexEnergy G v := by
    rw [randicVertexEnergy_eq_sum_eigMat]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, mul_pow, hsgn_sq, Real.sq_sqrt (abs_nonneg _), one_mul]
  rw [hlhs, hsum1, hsum2, randicMatrix_apply_of_adj G hadj] at hcs
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hadj)
  have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_adj G hadj.symm)
  have hsq_lhs : (1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) ^ 2 =
      1 / ((G.degree u : ℝ) * G.degree v) := by
    rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hdu.le hdv.le)]
  linarith

end Theorems38And39

end Papers.arxiv_2509_22539
