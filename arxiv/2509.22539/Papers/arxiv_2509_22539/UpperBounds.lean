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
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Supremum Vertex Energy and Star Characterization (Theorems 3.4–3.5)

This module formalizes Theorems 3.4 and 3.5 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and
E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`):

1. **Global upper bound and star center attainment (Theorem 3.4)**: $\mathcal{RE}_G(v) \le 1$ for
   every vertex $v$ of a finite simple graph $G$, with equality $\mathcal{RE}_G(c) = 1$ when $G$
   is a star graph on at least two vertices centered at $c$.
2. **Neighborhood degree-sum upper bound and star characterization (Theorem 3.5)**:
   $\mathcal{RE}_G(v) \le \sqrt{\frac{1}{d_v} \sum_{u \sim v} \frac{1}{d_u}}$, with equality on
   connected graphs with $n \ge 2$ vertices if and only if $G$ is the star graph centered at $v$.

## Main declarations

- `randicVertexEnergy_le_one`, `randicVertexEnergy_eq_one_of_isStarCenter` (Theorem 3.4).
- `randicVertexEnergy_le_sqrt_sq_diag`, `randicVertexEnergy_eq_sqrt_sq_diag_iff` (Theorem 3.5).

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 3, Theorems 3.4 and 3.5 (lines 179–207).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

section VertexEnergyUpperBounds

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
  rw [randicEigenvalues_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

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

/-- For every vertex `v` of a finite simple graph `G`, $\mathcal{RE}_G(v) \le 1$. -/
theorem randicVertexEnergy_le_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : randicVertexEnergy G v ≤ 1 := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs]
  calc
    ∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * |hH.eigenvalues j|
        ≤ ∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have heig : hH.eigenvalues j = randicEigenvalues G (e.symm j) := by
            rw [randicEigenvalues_eq_eigenvalues, Equiv.apply_symm_apply]
          rw [heig]
          exact abs_randicEigenvalues_le_one G (e.symm j)
    _ = 1 := by simpa only [mul_one] using eigenvectorUnitary_row_sq_sum G v

private lemma randicMatrix_starGraph_pow_three [DecidableEq V] (hcard : 2 ≤ Fintype.card V)
    (c : V) :
    (randicMatrix (SimpleGraph.starGraph c)) ^ 3 = randicMatrix (SimpleGraph.starGraph c) := by
  let S := SimpleGraph.starGraph c
  let d : ℝ := (Fintype.card V - 1 : ℕ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hdeg_c : (S.degree c : ℝ) = d := by simp [S, d]
  have hdeg_ne : ∀ {u : V}, u ≠ c → (S.degree u : ℝ) = 1 := fun hu ↦ by
    simp [S, SimpleGraph.degree_starGraph_of_ne_center hu]
  have hR_c : ∀ {u : V}, u ≠ c → randicMatrix S c u = 1 / Real.sqrt d := fun hu ↦ by
    rw [randicMatrix_apply_of_adj S (SimpleGraph.starGraph_center_adj hu.symm), hdeg_c,
      hdeg_ne hu, mul_one]
  have hR_u : ∀ {u : V}, u ≠ c → randicMatrix S u c = 1 / Real.sqrt d := fun hu ↦ by
    rw [randicMatrix_apply_of_adj S (SimpleGraph.starGraph_center_adj' hu.symm), hdeg_c,
      hdeg_ne hu, one_mul]
  have hR_leaf : ∀ {u v : V}, u ≠ c → v ≠ c → randicMatrix S u v = 0 := fun hu hv ↦ by
    simp [randicMatrix_apply, S, SimpleGraph.starGraph_adj, hu, hv]
  have hR2 :
      ∀ u v : V,
        ((randicMatrix S) ^ 2) u v =
          if u = c ∧ v = c then 1 else if u ≠ c ∧ v ≠ c then 1 / d else 0 := by
    intro u v
    rw [sq, Matrix.mul_apply]
    by_cases huc : u = c <;> by_cases hvc : v = c
    · subst u v
      simp only [and_self, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      simp only [randicMatrix_apply_self, mul_zero, zero_add]
      have hterm :
          ∀ w ∈ Finset.univ.erase c, randicMatrix S c w * randicMatrix S w c = 1 / d := by
        intro w hw
        have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
        rw [hR_c hwc, hR_u hwc]
        have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
        linarith [hsq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hd_pos.ne'
    · subst u
      simp only [true_and, hvc, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      simp only [randicMatrix_apply_self, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [hR_leaf (Finset.mem_erase.mp hw).1 hvc, mul_zero]
    · subst v
      simp only [huc, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      simp only [randicMatrix_apply_self, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [hR_leaf huc (Finset.mem_erase.mp hw).1, zero_mul]
    · simp only [huc, hvc, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hrest :
          ∑ w ∈ Finset.univ.erase c, randicMatrix S u w * randicMatrix S w v = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by rw [hR_leaf huc (Finset.mem_erase.mp hw).1, zero_mul]
      rw [hrest, add_zero, hR_u huc, hR_c hvc]
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
      linarith [hsq]
  ext u v
  rw [pow_succ, Matrix.mul_apply]
  by_cases huc : u = c <;> by_cases hvc : v = c
  · subst u v
    simp only [randicMatrix_apply_self]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwc : w = c
    · subst w; simp
    · rw [hR2 c w]; simp [hwc]
  · subst u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hR2 c c]
    simp only [and_self, ↓reduceIte, one_mul]
    have hrest :
        ∑ w ∈ Finset.univ.erase c, ((randicMatrix S) ^ 2) c w * randicMatrix S w v = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
        rw [hR2 c w]; simp [hwc]
    rw [hrest, add_zero]
  · subst v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hR2 u c]
    simp only [huc, and_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_mul, zero_add]
    have hterm :
        ∀ w ∈ Finset.univ.erase c,
          ((randicMatrix S) ^ 2) u w * randicMatrix S w c = (1 / d) * (1 / Real.sqrt d) := by
      intro w hw
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      rw [hR2 u w, hR_u hwc]
      simp [huc, hwc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, nsmul_eq_mul, hR_u huc]
    change d * ((1 / d) * (1 / Real.sqrt d)) = 1 / Real.sqrt d
    field_simp [hd_pos.ne']
  · rw [hR_leaf huc hvc, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), hR2 u c]
    simp only [huc, and_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hR_leaf (Finset.mem_erase.mp hw).1 hvc, mul_zero]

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
      ∀ u ∈ Finset.univ.erase c, (1 / ((SimpleGraph.starGraph c).degree u : ℝ)) = 1 := fun u hu ↦ by
    simp [SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hu).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hne0

private lemma randicVertexEnergy_starGraph_center [DecidableEq V] (hcard : 2 ≤ Fintype.card V)
    (c : V) : randicVertexEnergy (SimpleGraph.starGraph c) c = 1 := by
  have hp_ann :
      Polynomial.aeval (randicMatrix (SimpleGraph.starGraph c))
        ((Polynomial.X : ℝ[X]) ^ 3 - Polynomial.X) = 0 := by
    simp [randicMatrix_starGraph_pow_three hcard c]
  have habs := absRandicMatrix_eq_of_annihilating_poly (SimpleGraph.starGraph c)
    ({-1, 0, 1} : Finset ℝ) ((Polynomial.X : ℝ[X]) ^ 3 - Polynomial.X) hp_ann
    (fun x hx ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at hx
      have hfac : x * (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h01 | h2
      · rcases mul_eq_zero.mp h01 with rfl | h1
        · simp
        · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2])
    ((Polynomial.X : ℝ[X]) ^ 2)
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
  rw [randicVertexEnergy_def, habs]
  simp only [map_pow, Polynomial.aeval_X, randicMatrix_sq_diag_eq]
  exact starGraph_sq_diag hcard c

/-- If `G` is a star graph on at least two vertices with center `c`, then $\mathcal{RE}_G(c) = 1$.
-/
theorem randicVertexEnergy_eq_one_of_isStarCenter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) {c : V}
    (hstar : G = SimpleGraph.starGraph c) :
    randicVertexEnergy G c = 1 := by
  subst hstar
  convert randicVertexEnergy_starGraph_center hcard c

/-- For any vertex `v` of a finite simple graph `G`,
$$\mathcal{RE}_G(v) \le \sqrt{\frac{1}{d_v}\sum_{u \sim v} \frac{1}{d_u}}.$$ -/
theorem randicVertexEnergy_le_sqrt_sq_diag [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v ≤
      Real.sqrt ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun j : V ↦ hH.eigenvectorUnitary.1 v j)
    (fun j : V ↦ hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|)
  have hlhs :
      (∑ j : V, hH.eigenvectorUnitary.1 v j *
        (hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|)) = randicVertexEnergy G v := by
    rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs :
      (∑ j : V, (hH.eigenvectorUnitary.1 v j * |hH.eigenvalues j|) ^ 2) =
        (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
    rw [← randicMatrix_sq_diag_eq G v,
      randicMatrix_pow_diag_eq_sum_sq_mul_pow G (eigenvectorUnitary_mul_transpose_self G)
        (randicMatrix_spectral_decomp G) 2 v]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]
  rw [hlhs, eigenvectorUnitary_row_sq_sum G v, one_mul, hrhs] at hcs
  exact Real.le_sqrt_of_sq_le hcs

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

/-- For a connected graph `G` with at least two vertices, equality holds in
`randicVertexEnergy_le_sqrt_sq_diag` if and only if `G = SimpleGraph.starGraph v`. -/
theorem randicVertexEnergy_eq_sqrt_sq_diag_iff [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    randicVertexEnergy G v =
      Real.sqrt ((1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ))) ↔
      G = SimpleGraph.starGraph v := by
  constructor
  · intro heq
    have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
    have hY := eigenvectorUnitary_mul_transpose_self G
    have hR := randicMatrix_spectral_decomp G
    have hrow := eigenvectorUnitary_row_sq_sum G v
    let E_v := randicVertexEnergy G v
    have hR2_nn :
        0 ≤ (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
      positivity
    have hsq_eq :
        E_v ^ 2 = (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
      rw [show E_v = randicVertexEnergy G v from rfl, heq, Real.sq_sqrt hR2_nn]
    have hvar :
        ∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * (|hH.eigenvalues j| - E_v) ^ 2 = 0 := by
      have hexp :
          (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * (|hH.eigenvalues j| - E_v) ^ 2) =
            (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j ^ 2) -
              2 * E_v * (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * |hH.eigenvalues j|) +
              E_v ^ 2 * (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_sq, sq_abs]
        ring
      rw [hexp, ← randicMatrix_pow_diag_eq_sum_sq_mul_pow G hY hR 2 v, randicMatrix_sq_diag_eq G v,
        ← randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v, hrow, ← hsq_eq]
      ring
    have hpoint :
        ∀ j : V, hH.eigenvectorUnitary.1 v j ≠ 0 → |hH.eigenvalues j| = E_v := by
      intro j hj
      have hj0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp
          hvar j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hj0 with h1 | h2
      · exact False.elim (hj (sq_eq_zero_iff.mp h1))
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j₀ : V := e ⟨0, by omega⟩
    have hj₀_eig : hH.eigenvalues j₀ = 1 := by
      rw [← randicEigenvalues_eq_eigenvalues]
      exact randicEigenvalues_zero_eq_one hconn hcard
    have hother_lt : ∀ j : V, j ≠ j₀ → hH.eigenvalues j < 1 := by
      intro j hj
      have hne : e.symm j ≠ ⟨0, by omega⟩ := fun h ↦
        hj (e.symm.injective (h.trans (e.symm_apply_apply _).symm))
      have hpos : 0 < (e.symm j).val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      have heig : hH.eigenvalues j = randicEigenvalues G (e.symm j) := by
        rw [randicEigenvalues_eq_eigenvalues, Equiv.apply_symm_apply]
      rw [heig]
      exact randicEigenvalues_one_lt_one hconn hcard (e.symm j) hpos
    have hj₀_sq := eigenvectorUnitary_zero_sq hconn hcard v
    have hdeg_v_pos : (0 : ℝ) < G.degree v :=
      Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
    have h2m_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
      have hsum : (G.degree v : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
        have hle : G.degree v ≤ ∑ u : V, G.degree u :=
          Finset.single_le_sum (f := fun u : V ↦ G.degree u) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ v)
        have hcast : (G.degree v : ℝ) ≤ ∑ u : V, (G.degree u : ℝ) := by exact_mod_cast hle
        have h2 : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        linarith
      linarith
    have hj₀_ne : hH.eigenvectorUnitary.1 v j₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hj₀_sq
      have hpos : 0 < (G.degree v : ℝ) / (2 * G.edgeFinset.card) := div_pos hdeg_v_pos h2m_pos
      linarith
    have hEv_one : E_v = 1 := by rw [← hpoint j₀ hj₀_ne, hj₀_eig, abs_one]
    have hdiag1 : ∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j = 0 := by
      have h1 := randicMatrix_pow_diag_eq_sum_sq_mul_pow G hY hR 1 v
      simp only [pow_one, randicMatrix_apply_self] at h1
      exact h1.symm
    have hzero_nonunit :
        ∀ j : V, j ≠ j₀ → hH.eigenvalues j ≠ -1 → (hH.eigenvectorUnitary.1 v j) ^ 2 = 0 := by
      intro j hj1 hj2
      by_contra hne0
      have hv_ne : hH.eigenvectorUnitary.1 v j ≠ 0 := fun h0 ↦
        hne0 (by rw [h0, zero_pow two_ne_zero])
      have habs := hpoint j hv_ne
      rw [hEv_one] at habs
      rcases (abs_eq (zero_le_one' ℝ)).mp habs with h1 | hm1
      · exact (hother_lt j hj1).ne h1
      · exact hj2 hm1
    have hsum_add :
        (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2) +
          (∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j) =
          2 * (hH.eigenvectorUnitary.1 v j₀) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest :
          ∑ j ∈ Finset.univ.erase j₀,
            ((hH.eigenvectorUnitary.1 v j) ^ 2 +
              (hH.eigenvectorUnitary.1 v j) ^ 2 * hH.eigenvalues j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        by_cases hj2 : hH.eigenvalues j = -1
        · rw [hj2]; ring
        · rw [hzero_nonunit j hj1 hj2]; ring
      rw [hrest, add_zero, hj₀_eig]; ring
    rw [hrow, hdiag1, add_zero, hj₀_sq] at hsum_add
    have hm_eq_dv : G.edgeFinset.card = G.degree v := by
      have hmul := congrArg (· * (2 * (G.edgeFinset.card : ℝ))) hsum_add
      rw [mul_assoc, div_mul_cancel₀ _ h2m_pos.ne'] at hmul
      have hreal : (G.edgeFinset.card : ℝ) = (G.degree v : ℝ) := by linarith
      exact Nat.cast_injective hreal
    let f_edge : G.neighborFinset v ↪ Sym2 V :=
      ⟨fun u ↦ s(v, u.1), fun u₁ u₂ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · have hv2 := (G.mem_neighborFinset v u₂.1).mp u₂.2
          exact False.elim (G.ne_of_adj hv2 h1)⟩
    have hmap_sub : Finset.map f_edge (G.neighborFinset v).attach ⊆ G.edgeFinset := by
      intro e he
      rw [Finset.mem_map] at he
      obtain ⟨u, _, rfl⟩ := he
      rw [SimpleGraph.mem_edgeFinset]
      exact (G.mem_neighborFinset v u.1).mp u.2
    have hmap_eq : Finset.map f_edge (G.neighborFinset v).attach = G.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le hmap_sub ?_
      rw [Finset.card_map, Finset.card_attach, G.card_neighborFinset_eq_degree, hm_eq_dv]
    ext a b
    rw [SimpleGraph.starGraph_adj]
    constructor
    · intro hadj
      have hmem : s(a, b) ∈ Finset.map f_edge (G.neighborFinset v).attach := by
        rw [hmap_eq, SimpleGraph.mem_edgeFinset]; exact hadj
      rw [Finset.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj.ne, Or.inl rfl⟩
      · exact ⟨hadj.ne, Or.inr rfl⟩
    · rintro ⟨hab, ha | hb⟩
      · subst ha
        obtain ⟨p⟩ := hconn.preconnected b a
        cases p with
        | nil => exact False.elim (hab rfl)
        | @cons _ w _ hbw _ =>
          have hmem : s(b, w) ∈ Finset.map f_edge (G.neighborFinset a).attach := by
            rw [hmap_eq, SimpleGraph.mem_edgeFinset]; exact hbw
          rw [Finset.mem_map] at hmem
          obtain ⟨u, _, hu⟩ := hmem
          rcases Sym2.eq_iff.mp hu with ⟨hba, _⟩ | ⟨_, hba⟩
          · exact False.elim (hab hba)
          · rw [← hba]; exact (G.mem_neighborFinset a u.1).mp u.2
      · subst hb
        obtain ⟨p⟩ := hconn.preconnected a b
        cases p with
        | nil => exact False.elim (hab rfl)
        | @cons _ w _ haw _ =>
          have hmem : s(a, w) ∈ Finset.map f_edge (G.neighborFinset b).attach := by
            rw [hmap_eq, SimpleGraph.mem_edgeFinset]; exact haw
          rw [Finset.mem_map] at hmem
          obtain ⟨u, _, hu⟩ := hmem
          rcases Sym2.eq_iff.mp hu with ⟨hba, _⟩ | ⟨_, hua⟩
          · exact False.elim (hab hba.symm)
          · rw [← hua]; exact ((G.mem_neighborFinset b u.1).mp u.2).symm
  · rintro rfl
    rw [randicVertexEnergy_eq_one_of_isStarCenter hcard rfl]
    have hsq1 :
        (1 / ((SimpleGraph.starGraph v).degree v : ℝ)) *
          ∑ u ∈ (SimpleGraph.starGraph v).neighborFinset v,
            (1 / ((SimpleGraph.starGraph v).degree u : ℝ)) = 1 := by
      convert starGraph_sq_diag hcard v
    rw [hsq1, Real.sqrt_one]

end VertexEnergyUpperBounds

end Papers.arxiv_2509_22539
