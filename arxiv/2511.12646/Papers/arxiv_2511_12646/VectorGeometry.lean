module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12646.KuramotoCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector Geometry of Kuramoto Equilibria and Second-Order Stationary Points

This module formalizes Section 4 of Wu–Brandes (`arXiv:2511.12646`, `04_vector_geometry.tex`),
recasting first- and second-order stationarity of the homogeneous Kuramoto energy in terms of
planar unit phasors `phasor (θ i) = (cos θ_i, sin θ_i)`:

1. **Alignment and Equilibrium**: `eq_vec`,
   `isEquilibrium_iff_exists_mul_phasor`, and the local-coherence normalization identity
   `norm_sum_phasor_eq_of_isEquilibrium`.
2. **Angles and Second-Order Stationarity**: `stable_eq`, the alignment
   dichotomy `stable_eq_sum_eq_zero_or_posCollinear`, and synchronized-neighborhood propagation
   `stable_eq_of_neighbors_sync`.

## Main declarations

- `Papers.arxiv_2511_12646.eq_vec`,
  `Papers.arxiv_2511_12646.isEquilibrium_iff_exists_mul_phasor`,
  `Papers.arxiv_2511_12646.norm_sum_phasor_eq_of_isEquilibrium`.
- `Papers.arxiv_2511_12646.stable_eq`,
  `Papers.arxiv_2511_12646.stable_eq_sum_eq_zero_or_posCollinear`,
  `Papers.arxiv_2511_12646.stable_eq_of_neighbors_sync`.

## Source correspondence

- `04_vector_geometry.tex`: Lemma `\label{eq-vec}` (`04_vector_geometry.tex:36-88`), Normalization
  remark (`04_vector_geometry.tex:90-105`), Lemma `\label{stable-eq}`
  (`04_vector_geometry.tex:121-138`), and alignment dichotomy remark
  (`04_vector_geometry.tex:126-129`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_12646

section VectorGeometry

variable {V : Type*} [Fintype V]

private lemma cos_sub_swap (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

private noncomputable def phasorOrth (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin t, Real.cos t]

private lemma inner_phasor_phasorOrth (t : ℝ) : inner ℝ (phasor t) (phasorOrth t) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, phasor_apply_zero, phasor_apply_one, phasorOrth,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma eq_smul_phasor_add_smul_phasorOrth (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    u = (inner ℝ u (phasor t)) • phasor t + (inner ℝ u (phasorOrth t)) • phasorOrth t := by
  refine PiLp.ext fun k ↦ ?_
  revert k
  rw [Fin.forall_fin_two]
  have h1 := Real.sin_sq_add_cos_sq t
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, phasor_apply_zero, phasor_apply_one, phasorOrth,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc u 0 = (Real.sin t ^ 2 + Real.cos t ^ 2) * u 0 := by rw [h1, one_mul]
      _ = _ := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, phasor_apply_zero, phasor_apply_one, phasorOrth,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc u 1 = (Real.sin t ^ 2 + Real.cos t ^ 2) * u 1 := by rw [h1, one_mul]
      _ = _ := by ring

private lemma inner_sum_phasor_phasorOrth (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    inner ℝ (∑ j ∈ G.neighborFinset i, phasor (θ j)) (phasorOrth (θ i)) =
      ∑ j ∈ G.neighborFinset i, Real.sin (θ j - θ i) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, phasor_apply_zero, phasor_apply_one, phasorOrth,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sin_sub]; ring

/-- Lemma `\label{eq-vec}` (`04_vector_geometry.tex:36-41`): `θ` is an equilibrium of the Kuramoto
model on `G` if and only if for each vertex `i`, the neighbor phasor sum equals
`(∑ j ∈ N(i), cos(θ_j - θ_i)) • v_i`. -/
theorem eq_vec (G : SimpleGraph V) [DecidableRel G.Adj] (θ : EuclideanSpace ℝ V) :
    IsEquilibrium G θ ↔
      ∀ i : V, ∑ j ∈ G.neighborFinset i, phasor (θ j) =
        (∑ j ∈ G.neighborFinset i, Real.cos (θ j - θ i)) • phasor (θ i) := by
  rw [isEquilibrium_iff_kuramotoRHS_eq_zero]
  constructor
  · intro h i
    have hcoord := congrArg (fun v : EuclideanSpace ℝ V ↦ v i) h
    rw [PiLp.zero_apply, kuramotoRHS_apply_eq_sum_neighborFinset] at hcoord
    let u := ∑ j ∈ G.neighborFinset i, phasor (θ j)
    have hdecomp := eq_smul_phasor_add_smul_phasorOrth u (θ i)
    have hu1 : inner ℝ u (phasor (θ i)) = ∑ j ∈ G.neighborFinset i, Real.cos (θ j - θ i) := by
      simp [u, sum_inner, inner_phasor_eq_cos]
    have hu2 : inner ℝ u (phasorOrth (θ i)) = 0 := by rw [inner_sum_phasor_phasorOrth, hcoord]
    rw [hu1, hu2, zero_smul, add_zero] at hdecomp
    exact hdecomp
  · intro h
    ext i
    rw [PiLp.zero_apply, kuramotoRHS_apply_eq_sum_neighborFinset, ← inner_sum_phasor_phasorOrth,
      h i, real_inner_smul_left, inner_phasor_phasorOrth, mul_zero]

/-- Existential vector-balance characterization of Kuramoto equilibria. -/
theorem isEquilibrium_iff_exists_mul_phasor (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    IsEquilibrium G θ ↔
      ∀ i : V, ∃ μi : ℝ, ∑ j ∈ G.neighborFinset i, phasor (θ j) = μi • phasor (θ i) := by
  refine ⟨fun h i ↦ ⟨_, (eq_vec G θ).mp h i⟩, fun h ↦ ?_⟩
  rw [isEquilibrium_iff_kuramotoRHS_eq_zero]
  ext i
  obtain ⟨μi, hμi⟩ := h i
  rw [PiLp.zero_apply, kuramotoRHS_apply_eq_sum_neighborFinset, ← inner_sum_phasor_phasorOrth,
    hμi, real_inner_smul_left, inner_phasor_phasorOrth, mul_zero]

/-- Remark (`04_vector_geometry.tex:90-105`): at an equilibrium, the norm of the neighbor phasor
sum at node `i` equals `|∑ j ∈ N(i), cos(θ_j - θ_i)|`. -/
theorem norm_sum_phasor_eq_of_isEquilibrium {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ V} (h : IsEquilibrium G θ) (i : V) :
    ‖∑ j ∈ G.neighborFinset i, phasor (θ j)‖ =
      |∑ j ∈ G.neighborFinset i, Real.cos (θ j - θ i)| := by
  rw [(eq_vec G θ).mp h i, norm_smul, Real.norm_eq_abs, norm_phasor, mul_one]

/-- Lemma `\label{stable-eq}` (`04_vector_geometry.tex:121-124`): at any second-order stationary
point `θ` of `kuramotoEnergy G`, every vertex `i` satisfies `∑ j ∈ N(i), v_j = μ_i • v_i` with
`μ_i ≥ 0`. -/
theorem stable_eq {G : SimpleGraph V} [DecidableRel G.Adj] {θ : EuclideanSpace ℝ V}
    (h : IsSOSP G θ) :
    ∀ i : V, ∃ μi : ℝ, 0 ≤ μi ∧
      ∑ j ∈ G.neighborFinset i, phasor (θ j) = μi • phasor (θ i) := by
  rw [isSOSP_iff_posSemidef] at h
  obtain ⟨heq, hpsd⟩ := h
  intro i
  refine ⟨∑ j ∈ G.neighborFinset i, Real.cos (θ j - θ i), ?_, (eq_vec G θ).mp heq i⟩
  have hdiag : 0 ≤ kuramotoHessian G θ i i := hpsd.diag_nonneg
  rw [kuramotoHessian_apply_diag] at hdiag
  have hdot := G.adjMatrix_dotProduct (α := ℝ) i (fun j ↦ Real.cos (θ i - θ j))
  rw [dotProduct] at hdot
  rw [hdot] at hdiag
  exact hdiag.trans_eq (Finset.sum_congr rfl fun j _ ↦ cos_sub_swap (θ i) (θ j))

/-- Alignment dichotomy remark (`04_vector_geometry.tex:126-129`): at a second-order stationary
point, each neighbor phasor sum either vanishes or is positively collinear with `phasor (θ i)`. -/
theorem stable_eq_sum_eq_zero_or_posCollinear {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ V} (h : IsSOSP G θ) (i : V) :
    ∑ j ∈ G.neighborFinset i, phasor (θ j) = 0 ∨
      PosCollinear (phasor (θ i)) (∑ j ∈ G.neighborFinset i, phasor (θ j)) := by
  obtain ⟨μi, hμi, hsum⟩ := stable_eq h i
  rcases hμi.eq_or_lt with rfl | hpos
  · left; simpa using hsum
  · right; exact posCollinear_symm (posCollinear_of_eq_smul_pos (phasor_ne_zero _) hpos hsum)

/-- If `θ` is second-order stationary, `N(i)` is nonempty, and all neighbors of `i` share the same
phasor `v`, then `i` itself has phasor `v`. -/
theorem stable_eq_of_neighbors_sync {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ V} (h : IsSOSP G θ) {i : V}
    (hne : (G.neighborFinset i).Nonempty) {v : EuclideanSpace ℝ (Fin 2)}
    (hsync : ∀ j ∈ G.neighborFinset i, phasor (θ j) = v) :
    phasor (θ i) = v := by
  rcases hne with ⟨j₀, hj₀⟩
  have hv_norm : ‖v‖ = 1 := by rw [← hsync j₀ hj₀, norm_phasor]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv_norm
  have hsum_v : ∑ j ∈ G.neighborFinset i, phasor (θ j) =
      ((G.neighborFinset i).card : ℝ) • v := by
    rw [Finset.sum_congr rfl hsync, Finset.sum_const]
    ext k; simp [nsmul_eq_mul]
  obtain ⟨μi, hμi, hsum_eq⟩ := stable_eq h i
  rw [hsum_v] at hsum_eq
  have hcard_pos : (0 : ℝ) < (G.neighborFinset i).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
  have hnz : ((G.neighborFinset i).card : ℝ) • v ≠ 0 := smul_ne_zero hcard_pos.ne' hv_ne
  have hμ_pos : 0 < μi := by
    rcases hμi.eq_or_lt with rfl | hpos
    · simp only [zero_smul] at hsum_eq; exact absurd hsum_eq hnz
    · exact hpos
  have hcol : PosCollinear (phasor (θ i)) v := by
    rw [posCollinear_iff]
    refine ⟨phasor_ne_zero _, hv_ne, ((G.neighborFinset i).card : ℝ) / μi,
      div_pos hcard_pos hμ_pos, ?_⟩
    have h1 : phasor (θ i) = μi⁻¹ • (((G.neighborFinset i).card : ℝ) • v) := by
      rw [hsum_eq, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    rw [h1, smul_smul, div_eq_inv_mul]
  exact eq_of_posCollinear_of_norm_one hcol (norm_phasor _) hv_norm

end VectorGeometry

end Papers.arxiv_2511_12646
