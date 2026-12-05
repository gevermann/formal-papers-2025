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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Properties of the Randić Matrix (Theorems 3.1–3.3)

This module formalizes Theorems 3.1–3.3 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and
E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`):

1. **Spectral radius and simplicity of `1` (Theorems 3.1–3.2)**: every eigenvalue $\lambda_i$ of
   $R(G)$ satisfies $|\lambda_i| \le 1$, with $\lambda_1 = 1$ attained by
   $x_v = \sqrt{\deg_G(v)}$ and having geometric/algebraic multiplicity $1$ when $G$ is connected
   with at least two vertices.
2. **Bipartite spectral symmetry (Theorem 3.3)**: for a connected graph $G$ on at least two
   vertices, $\lambda_{n+1-i} = -\lambda_i$ for all $i$ if and only if $G$ is bipartite.

## Main declarations

- `randicEigenvalues_le_one`, `abs_randicEigenvalues_le_one`, `randicMatrix_mulVec_sqrt_degree`,
  `one_mem_spectrum_randicMatrix_of_adj`, `one_mem_spectrum_randicMatrix`,
  `randicEigenvalues_zero_eq_one` (Theorem 3.1).
- `finrank_ker_randicMatrix_sub_one_eq_one`, `randicEigenvalues_one_lt_one` (Theorem 3.2).
- `randicEigenvalues_symm_iff_isBipartite` (Theorem 3.3).

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 3, Theorems 3.1–3.3 (lines 168–176).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

/-! ### 1. Spectral Radius and Simplicity of `1` (Theorems 3.1–3.2) -/

section SpectralRadiusAndMultiplicity

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact degree_pos_of_adj G hadj

private lemma randicMatrix_quad_form_le_norm_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → ℝ) :
    ∑ u : V, ∑ v : V, randicMatrix G u v * z u * z v ≤ ∑ u : V, z u ^ 2 := by
  have hpair :
      2 * ∑ u : V, ∑ v : V, randicMatrix G u v * z u * z v ≤
        ∑ u : V, ∑ v : V,
          if G.Adj u v then z u ^ 2 / (G.degree u : ℝ) + z v ^ 2 / (G.degree v : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, randicMatrix_apply_of_adj G hadj]
      have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hadj)
      have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_adj G hadj.symm)
      have hrewrite :
          1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) * z u * z v =
            (z u / Real.sqrt (G.degree u)) * (z v / Real.sqrt (G.degree v)) := by
        rw [Real.sqrt_mul hdu.le]; ring
      have hamgm := two_mul_le_add_sq (z u / Real.sqrt (G.degree u)) (z v / Real.sqrt (G.degree v))
      have hsq_u : (z u / Real.sqrt (G.degree u)) ^ 2 = z u ^ 2 / (G.degree u : ℝ) := by
        rw [div_pow, Real.sq_sqrt hdu.le]
      have hsq_v : (z v / Real.sqrt (G.degree v)) ^ 2 = z v ^ 2 / (G.degree v : ℝ) := by
        rw [div_pow, Real.sq_sqrt hdv.le]
      linarith
    · simp [randicMatrix_apply, hadj]
  have hrow :
      (∑ u : V, ∑ v : V, if G.Adj u v then z u ^ 2 / (G.degree u : ℝ) else 0) ≤
        ∑ u : V, z u ^ 2 := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hsum_u :
        (∑ v : V, if G.Adj u v then z u ^ 2 / (G.degree u : ℝ) else 0) =
          (G.degree u : ℝ) * (z u ^ 2 / (G.degree u : ℝ)) := by
      have hfilt : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        ← G.card_neighborFinset_eq_degree]
    rw [hsum_u]
    by_cases hd0 : G.degree u = 0
    · simp [hd0, sq_nonneg]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)]
  have hcol :
      (∑ u : V, ∑ v : V, if G.Adj u v then z v ^ 2 / (G.degree v : ℝ) else 0) ≤
        ∑ u : V, z u ^ 2 := by
    rw [Finset.sum_comm]
    have hcomm :
        (∑ v : V, ∑ u : V, if G.Adj u v then z v ^ 2 / (G.degree v : ℝ) else 0) =
          ∑ v : V, ∑ u : V, if G.Adj v u then z v ^ 2 / (G.degree v : ℝ) else 0 :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]
    rw [hcomm]; exact hrow
  have hsplit :
      (∑ u : V, ∑ v : V,
        if G.Adj u v then z u ^ 2 / (G.degree u : ℝ) + z v ^ 2 / (G.degree v : ℝ) else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then z u ^ 2 / (G.degree u : ℝ) else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then z v ^ 2 / (G.degree v : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  linarith

/-- Every ordered Randić eigenvalue is bounded above by `1`. -/
theorem randicEigenvalues_le_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : randicEigenvalues G i ≤ 1 := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := (hH.eigenvectorBasis (e i)).ofLp
  have hv_norm : ∑ u : V, v u ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) (hH.eigenvectorBasis.norm_eq_one (e i))
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow, v] using h1
  have hmulv : randicMatrix G *ᵥ v = (randicEigenvalues G i) • v := by
    have h := hH.mulVec_eigenvectorBasis (e i)
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH,
      ← randicEigenvalues_eq_eigenvalues₀] at h
    exact h
  have hquad : ∑ u : V, ∑ w : V, randicMatrix G u w * v u * v w = randicEigenvalues G i := by
    have h1 : ∑ u : V, v u * (randicMatrix G *ᵥ v) u = randicEigenvalues G i := by
      simp only [hmulv, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ u : V, v u * (randicEigenvalues G i * v u)
            = randicEigenvalues G i * ∑ u : V, v u ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = randicEigenvalues G i := by rw [hv_norm, mul_one]
    rw [← h1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [← hquad]
  exact (randicMatrix_quad_form_le_norm_sq G v).trans hv_norm.le

/-- Every eigenvalue $\lambda_i$ of the Randić matrix $R(G)$ satisfies $|\lambda_i| \le 1$. -/
theorem abs_randicEigenvalues_le_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : |randicEigenvalues G i| ≤ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have hle := G.abs_weightedAdjEigenvalues_le_weightedSpectralRadius SimpleGraph.randicWeight
    SimpleGraph.randicWeight_comm (fun _ _ _ ↦ SimpleGraph.randicWeight_nonneg _ _) i
  rw [SimpleGraph.weightedSpectralRadius_def, ← randicEigenvalues_def] at hle
  exact hle.trans (randicEigenvalues_le_one G ⟨0, Fintype.card_pos⟩)

/-- The vector $x_v = \sqrt{\deg_G(v)}$ is fixed by `randicMatrix G` for every finite simple graph
$G$. -/
theorem randicMatrix_mulVec_sqrt_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix G *ᵥ (fun v : V ↦ Real.sqrt (G.degree v)) =
      fun v : V ↦ Real.sqrt (G.degree v) := by
  ext u
  simp only [Matrix.mulVec, dotProduct]
  by_cases hd0 : G.degree u = 0
  · have hno : ∀ v : V, ¬ G.Adj u v := fun v hadj ↦ Nat.ne_of_gt (degree_pos_of_adj G hadj) hd0
    simp [hd0, randicMatrix_apply, hno]
  · have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hfilt :
        (∑ v : V, randicMatrix G u v * Real.sqrt (G.degree v)) =
          ∑ v ∈ G.neighborFinset u, (1 / Real.sqrt (G.degree u)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_adj G hadj.symm)
        rw [randicMatrix_apply_of_adj G hadj, Real.sqrt_mul hdu.le]
        field_simp [(Real.sqrt_pos.mpr hdv).ne']
      · intro v _ hv
        have hnot : ¬ G.Adj u v := by simpa [SimpleGraph.mem_neighborFinset] using hv
        simp [randicMatrix_apply, hnot]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
      Real.mul_self_sqrt hdu.le
    field_simp [(Real.sqrt_pos.mpr hdu).ne']
    linarith [hsq]

private lemma mem_spectrum_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {μ : ℝ} {x : n → ℝ} (hx : x ≠ 0) (heig : M *ᵥ x = μ • x) :
    μ ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hzero : (algebraMap ℝ (Matrix n n ℝ) μ - M) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, sub_self]
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at hzero
  have hinv := congrArg ((↑u⁻¹ : Matrix n n ℝ) *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hx hinv

/-- If `G` has at least one edge, then `1` lies in the spectrum of `randicMatrix G`. -/
theorem one_mem_spectrum_randicMatrix_of_adj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    (1 : ℝ) ∈ spectrum ℝ (randicMatrix G) := by
  let x : V → ℝ := fun w ↦ Real.sqrt (G.degree w)
  have hx : x ≠ 0 := fun h0 ↦ by
    have hu := congrFun h0 u
    simp only [x, Pi.zero_apply, Real.sqrt_eq_zero'] at hu
    have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hadj)
    linarith
  exact mem_spectrum_of_mulVec_eq hx (by rw [one_smul]; exact randicMatrix_mulVec_sqrt_degree G)

/-- For any connected graph `G` with at least two vertices, `1 ∈ spectrum ℝ (randicMatrix G)`. -/
theorem one_mem_spectrum_randicMatrix [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (1 : ℝ) ∈ spectrum ℝ (randicMatrix G) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact one_mem_spectrum_randicMatrix_of_adj G hadj

/-- For any connected graph `G` with at least two vertices, the largest Randić eigenvalue is `1`.
-/
theorem randicEigenvalues_zero_eq_one [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    randicEigenvalues G ⟨0, by omega⟩ = 1 := by
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  have hmem := one_mem_spectrum_randicMatrix hconn hcard
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨u, hu⟩ := hmem
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : randicEigenvalues G (e.symm u) = 1 := by
    rw [randicEigenvalues_eq_eigenvalues₀,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, Equiv.apply_symm_apply]
    exact hu
  have hle1 := randicEigenvalues_le_one G ⟨0, by omega⟩
  have hge1 : 1 ≤ randicEigenvalues G ⟨0, by omega⟩ := by
    rw [← heq]
    exact randicEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le _))
  linarith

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
      field_simp [hsqrt_ne u] at hmul
      rw [Real.sq_sqrt (hdeg_pos u).le] at hmul
      linarith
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
  have hall : ∀ v : V, w v = w v₀ := by
    intro v
    obtain ⟨p⟩ := hconn.preconnected v₀ v
    have hwalk : ∀ {a b : V}, G.Walk a b → w a = w v₀ → w b = w v₀ := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hadj _ ih => exact fun hx ↦ ih (hadj_eq hx hadj)
    exact hwalk p rfl
  exact ⟨w v₀, funext fun v ↦ by simp only [Pi.smul_apply, smul_eq_mul, hz_eq v, hall v]⟩

/-- For a connected graph `G` with at least two vertices, `1` has geometric multiplicity `1` in
`randicMatrix G`. -/
theorem finrank_ker_randicMatrix_sub_one_eq_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (randicMatrix G - 1))) = 1 := by
  let x₀ : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  have hx₀_mem : x₀ ∈ LinearMap.ker (Matrix.toLin' (randicMatrix G - 1)) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      randicMatrix_mulVec_sqrt_degree, sub_self]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := congrFun h0 v
    simp only [x₀, Pi.zero_apply, Real.sqrt_eq_zero'] at hv
    have hpos : (0 : ℝ) < G.degree v :=
      Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
    linarith
  have hle_span :
      LinearMap.ker (Matrix.toLin' (randicMatrix G - 1)) ≤
        Submodule.span ℝ ({x₀} : Set (V → ℝ)) := by
    intro z hz
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hz
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_randicMatrix_mulVec_eq_self hconn hcard hz
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton x₀))
  have hle_one : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (randicMatrix G - 1))) ≤ 1 :=
    (Submodule.finrank_mono hle_span).trans (finrank_span_singleton hx₀_ne).le
  have hge_one : 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (randicMatrix G - 1))) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
      rw [hbot, Submodule.mem_bot] at hx₀_mem
      exact hx₀_ne hx₀_mem
  omega

/-- For a connected graph `G` with at least two vertices, every eigenvalue after the first
satisfies `randicEigenvalues G i < 1`. -/
theorem randicEigenvalues_one_lt_one [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (i : Fin (Fintype.card V)) (hi : 0 < i.val) :
    randicEigenvalues G i < 1 := by
  by_contra! hge
  have hi_eq : randicEigenvalues G i = 1 := le_antisymm (randicEigenvalues_le_one G i) hge
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hi₀_eq : randicEigenvalues G i₀ = 1 := randicEigenvalues_zero_eq_one hconn hcard
  have hne : i₀ ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₀] at hv
    omega
  have hH : Matrix.IsHermitian (randicMatrix G) := isHermitian_randicMatrix G
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hH.eigenvectorBasis
  let K := LinearMap.ker (Matrix.toLin' (randicMatrix G - 1))
  have hmem (k : Fin (Fintype.card V)) (hk : randicEigenvalues G k = 1) : (b (e k)).ofLp ∈ K := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hmul := hH.mulVec_eigenvectorBasis (e k)
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH,
      ← randicEigenvalues_eq_eigenvalues₀] at hmul
    rw [hmul, hk, one_smul, sub_self]
  let f : Bool → K := fun b₀ ↦
    if b₀ then ⟨(b (e i₀)).ofLp, hmem i₀ hi₀_eq⟩ else ⟨(b (e i)).ofLp, hmem i hi_eq⟩
  have hli : LinearIndependent ℝ f := by
    have horth : Orthonormal ℝ (fun b₀ : Bool ↦ if b₀ then b (e i₀) else b (e i)) := by
      refine ⟨fun b₀ ↦ by cases b₀ <;> exact b.norm_eq_one _, fun b₁ b₂ h12 ↦ ?_⟩
      cases b₁ <;> cases b₂
      · exact False.elim (h12 rfl)
      · exact b.inner_eq_zero (fun h ↦ hne (e.injective h).symm)
      · exact b.inner_eq_zero (fun h ↦ hne (e.injective h))
      · exact False.elim (h12 rfl)
    have hli0 := horth.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro g hg
    refine hli0 g ?_
    ext v
    have hgv := congrFun (congrArg Subtype.val hg) v
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply, f] at hgv
    simpa [Fintype.sum_bool] using hgv
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_bool, finrank_ker_randicMatrix_sub_one_eq_one hconn hcard] at hcard_le
  omega

end SpectralRadiusAndMultiplicity

/-! ### 2. Bipartite Spectral Symmetry (Theorem 3.3) -/

section BipartiteSymmetry

variable {V : Type*} [Fintype V]

/-- For a connected graph `G` with at least two vertices, the spectrum of `randicMatrix G` is
symmetric about `0` if and only if `G` is bipartite. -/
theorem randicEigenvalues_symm_iff_isBipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (∀ i : Fin (Fintype.card V), randicEigenvalues G (Fin.rev i) = -randicEigenvalues G i) ↔
      G.IsBipartite := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := (isHermitian_randicMatrix G).eigenvectorBasis
  constructor
  · intro hsymm
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hneg1 : randicEigenvalues G (Fin.rev i₀) = -1 := by
      rw [hsymm i₀, randicEigenvalues_zero_eq_one hconn hcard]
    let z : V → ℝ := (b (e (Fin.rev i₀))).ofLp
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have h1 := b.norm_eq_one (e (Fin.rev i₀))
      have h0' : b (e (Fin.rev i₀)) = 0 := WithLp.ofLp_injective (p := 2) h0
      simp [h0'] at h1
    have hz_eig : randicMatrix G *ᵥ z = -z := by
      have h := (isHermitian_randicMatrix G).mulVec_eigenvectorBasis (e (Fin.rev i₀))
      have heig : (isHermitian_randicMatrix G).eigenvalues (e (Fin.rev i₀)) =
          randicEigenvalues G (Fin.rev i₀) := by
        rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (isHermitian_randicMatrix G),
          ← randicEigenvalues_eq_eigenvalues₀]
      rw [heig, hneg1, neg_one_smul] at h
      exact h
    let w : V → ℝ := fun v ↦ z v / Real.sqrt (G.degree v)
    have hdeg_pos : ∀ v : V, (0 : ℝ) < G.degree v := fun v ↦
      Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard v)
    have hsqrt_ne : ∀ v : V, Real.sqrt (G.degree v) ≠ 0 := fun v ↦
      (Real.sqrt_pos.mpr (hdeg_pos v)).ne'
    have hz_eq : ∀ v : V, z v = w v * Real.sqrt (G.degree v) := fun v ↦
      (div_mul_cancel₀ (z v) (hsqrt_ne v)).symm
    have hrow_sum : ∀ u : V, ∑ v ∈ G.neighborFinset u, w v = -(G.degree u : ℝ) * w u := by
      intro u
      have hrow := congrFun hz_eig u
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at hrow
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
      have hmul := congrArg (· * Real.sqrt (G.degree u)) hrow
      have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
        Real.mul_self_sqrt (hdeg_pos u).le
      field_simp [hsqrt_ne u] at hmul
      have hsq_pow : Real.sqrt (G.degree u) ^ 2 = (G.degree u : ℝ) :=
        Real.sq_sqrt (hdeg_pos u).le
      rw [hsq_pow] at hmul
      linarith
    have hsq_sum : ∑ u : V, ∑ v ∈ G.neighborFinset u, (w u + w v) ^ 2 = 0 := by
      have hexp :
          (∑ u : V, ∑ v ∈ G.neighborFinset u, (w u + w v) ^ 2) =
            (∑ u : V, ∑ v ∈ G.neighborFinset u, w u ^ 2) +
              2 * (∑ u : V, ∑ v ∈ G.neighborFinset u, w u * w v) +
              (∑ u : V, ∑ v ∈ G.neighborFinset u, w v ^ 2) := by
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring
      have h1 :
          (∑ u : V, ∑ v ∈ G.neighborFinset u, w u ^ 2) = ∑ u : V, (G.degree u : ℝ) * w u ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have h2 :
          (∑ u : V, ∑ v ∈ G.neighborFinset u, w u * w v) =
            -(∑ u : V, (G.degree u : ℝ) * w u ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum, hrow_sum u]; ring
      have h3 :
          (∑ u : V, ∑ v ∈ G.neighborFinset u, w v ^ 2) = ∑ u : V, (G.degree u : ℝ) * w u ^ 2 := by
        have hrew :
            (∑ u : V, ∑ v ∈ G.neighborFinset u, w v ^ 2) =
              ∑ u : V, ∑ v : V, if G.Adj u v then w v ^ 2 else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            have hfilt : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
              ext v; simp [SimpleGraph.mem_neighborFinset]
            rw [← Finset.sum_filter, hfilt]
        rw [hrew, Finset.sum_comm]
        have hrew2 :
            (∑ v : V, ∑ u : V, if G.Adj u v then w v ^ 2 else 0) =
              ∑ v : V, ∑ u ∈ G.neighborFinset v, w v ^ 2 :=
          Finset.sum_congr rfl fun v _ ↦ by
            have hfilt : Finset.univ.filter (fun u ↦ G.Adj u v) = G.neighborFinset v := by
              ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
            rw [← Finset.sum_filter, hfilt]
        rw [hrew2]; exact h1
      linarith
    have hadj_neg : ∀ {u v : V}, G.Adj u v → w v = -w u := by
      intro u v hadj
      have hu0 : ∑ x ∈ G.neighborFinset u, (w u + w x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsq_sum u (Finset.mem_univ u)
      have hv0 : (w u + w v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hu0 v
          ((G.mem_neighborFinset u v).mpr hadj)
      linarith [sq_eq_zero_iff.mp hv0]
    have hw_ne : ∃ v₀ : V, w v₀ ≠ 0 := by
      by_contra! hall0
      exact hz_ne (funext fun v ↦ by simp [hz_eq v, hall0 v])
    obtain ⟨v₀, hv₀⟩ := hw_ne
    have hall_ne : ∀ v : V, w v ≠ 0 := by
      intro v
      obtain ⟨p⟩ := hconn.preconnected v₀ v
      have hwalk : ∀ {a b : V}, G.Walk a b → w a ≠ 0 → w b ≠ 0 := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hadj _ ih =>
          exact fun hx ↦ ih (by rw [hadj_neg hadj]; exact neg_ne_zero.mpr hx)
      exact hwalk p hv₀
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {v : V | 0 < w v}) (t := {v : V | w v < 0}) ?_
    refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_, fun u v hadj ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq] at hv1 hv2; linarith
    · have hne := hall_ne u
      have hneg := hadj_neg hadj
      simp only [Set.mem_ofPred_eq]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, by linarith⟩
      · exact Or.inl ⟨hgt, by linarith⟩
  · intro hbip
    obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
    let sign : V → ℝ := fun v ↦ if v ∈ s then 1 else -1
    have hsign_sq : ∀ v : V, sign v * sign v = 1 := fun v ↦ by
      by_cases hv : v ∈ s <;> simp [sign, hv]
    have hsign_adj : ∀ {u v : V}, G.Adj u v → sign u * sign v = -1 := by
      intro u v hadj
      rcases hst.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hv' : v ∉ s := Set.disjoint_right.mp hst.disjoint hv
        simp [sign, hu, hv']
      · have hu' : u ∉ s := Set.disjoint_right.mp hst.disjoint hu
        simp [sign, hu', hv]
    let S : Matrix V V ℝ := Matrix.diagonal sign
    have hSS : S * S = 1 := by
      ext u v
      by_cases huv : u = v <;> simp [S, Matrix.one_apply, huv, hsign_sq]
    have hSRS : S * randicMatrix G * S = -randicMatrix G := by
      ext u v
      simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.neg_apply, mul_ite, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hadj : G.Adj u v
      · have hs := hsign_adj hadj
        calc
          sign u * randicMatrix G u v * sign v
              = (sign u * sign v) * randicMatrix G u v := by ring
          _ = -randicMatrix G u v := by rw [hs]; ring
      · simp [randicMatrix_apply, hadj]
    have hcp_neg : (-randicMatrix G).charpoly = (randicMatrix G).charpoly := by
      calc
        (-randicMatrix G).charpoly
            = ((S * randicMatrix G) * S).charpoly := by rw [← hSRS]
        _ = (S * (S * randicMatrix G)).charpoly := Matrix.charpoly_mul_comm _ _
        _ = ((S * S) * randicMatrix G).charpoly := by rw [Matrix.mul_assoc]
        _ = (randicMatrix G).charpoly := by rw [hSS, Matrix.one_mul]
    have hnegH : (-randicMatrix G).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, (isHermitian_randicMatrix G).eq]
    have hH := isHermitian_randicMatrix G
    have hfn_eq : List.ofFn hnegH.eigenvalues₀ = List.ofFn hH.eigenvalues₀ := by
      have hs1 := hnegH.sort_roots_charpoly_eq_eigenvalues₀
      have hs2 := hH.sort_roots_charpoly_eq_eigenvalues₀
      rw [hcp_neg, hs2] at hs1
      exact hs1.symm
    have hneg_eig_apply : ∀ k : Fin (Fintype.card V), hnegH.eigenvalues₀ k = hH.eigenvalues₀ k :=
      fun k ↦ by simpa using congrArg (fun l ↦ l[k.val]?) hfn_eq
    have hrev_spec :
        ∀ k : Fin (Fintype.card V), hnegH.eigenvalues₀ k = -hH.eigenvalues₀ (Fin.rev k) := by
      let origB := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
        finrank_euclideanSpace
      let negB : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
        origB.reindex Fin.revPerm
      have hanti :
          Antitone (fun k : Fin (Fintype.card V) ↦ -hH.eigenvalues₀ (Fin.rev k)) :=
        fun _ _ hkl ↦ neg_le_neg (hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hkl))
      have heig_neg :
          ∀ k : Fin (Fintype.card V),
            (-randicMatrix G).toEuclideanLin (negB k) =
              (-hH.eigenvalues₀ (Fin.rev k)) • negB k := by
        intro k
        have hneg_vec :
            (-randicMatrix G).toEuclideanLin (negB k) =
              -((randicMatrix G).toEuclideanLin (negB k)) := by
          ext u
          simp [Matrix.toLpLin_apply]
        have hnegBk : negB k = origB (Fin.rev k) := by
          simp [negB]
        rw [hneg_vec, hnegBk]
        have happ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
          finrank_euclideanSpace (Fin.rev k)
        change (randicMatrix G).toEuclideanLin (origB (Fin.rev k)) =
          (hH.eigenvalues₀ (Fin.rev k)) • (origB (Fin.rev k)) at happ
        rw [happ, neg_smul]
      have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hnegH)
        finrank_euclideanSpace negB hanti heig_neg
      intro k
      exact congrFun heq k
    intro i
    have h1 := hneg_eig_apply (Fin.rev i)
    rw [hrev_spec (Fin.rev i), Fin.rev_rev] at h1
    have hpos_def : hH.eigenvalues₀ i = randicEigenvalues G i := by
      rw [randicEigenvalues_eq_eigenvalues₀]
    have hrev_def : hH.eigenvalues₀ (Fin.rev i) = randicEigenvalues G (Fin.rev i) := by
      rw [randicEigenvalues_eq_eigenvalues₀]
    linarith

end BipartiteSymmetry

end Papers.arxiv_2509_22539

