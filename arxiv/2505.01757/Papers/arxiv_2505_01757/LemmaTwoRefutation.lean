module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TensorProduct
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2505_01757.LinObservability
public import Papers.arxiv_2505_01757.StructuralObservability
public import Papers.arxiv_2505_01757.EstimatorDesign

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Case-2 Refutations and Non-Vacuity Witness for Lemma 2 (`arXiv:2505.01757v1`)

This module formalizes the Case-2 counterexamples and non-vacuity witness for **Lemma 2**
(`\label{lem_sc}`, `link-rev3.tex:273-278`) of `arXiv:2505.01757v1` under standard Lean axioms:

* `lemma_two_kronecker_kalman_obs_refutation`: strong connectivity of `W` (symmetric,
  row-stochastic, strictly positive everywhere so `W₂.supportDigraph = ⊤` and
  `influenceDigraph W₂ = ⊤`), invertible nonzero-diagonal `A`, centralized `(A, C)` observability,
  individual local observability `(A, C_i)` at every sensor, and genuine Kronecker structural
  observability `IsStructurallyObservable ((influenceDigraph W₂).tensorProd (influenceDigraph A))
  (sharedMeasurementMatrix C_loc)` do **not** imply algebraic Kalman observability
  `IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc)` or Schur stabilizability even with an
  unconstrained feedback gain `K`.
* `lemma_two_hypotheses_nonvacuous`: unconditional joint non-vacuity witness satisfying every
  standing hypothesis together with genuine Kalman observability
  `IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc)`.
* `lemma_two_blockDiag_exists_eig_gt_three` and `lemma_two_blockDiag_not_schurStabilizable`: on the
  exact non-vacuous Kalman-observable instance from `lemma_two_hypotheses_nonvacuous` (where an
  unconstrained stabilizing `K` exists), **no** block-diagonal gain `K = blockDiag K_loc`
  Schur-stabilizes `errorTransitionMatrix W₂ A C_loc K_loc` (every choice admits a complex
  eigenvalue with `3 < ‖μ‖`).
-/

public section

namespace Papers.arxiv_2505_01757

open Filter Matrix Relation
open scoped Kronecker Topology

section LemmaTwoKroneckerAndKalman

/-- Counterexample showing that strong connectivity of `W` (symmetric, row-stochastic with strictly
positive entries everywhere so `W₂.supportDigraph = ⊤` and `influenceDigraph W₂ = ⊤`), invertible
`A` with nonzero diagonal entries, centralized `(A, C)` observability, individual local
observability `(A, C_i)` at every sensor, and Kronecker structural observability do not imply
Kalman observability of `(W₂ ⊗ₖ A, sharedMeasurementMatrix C_loc)` or Schur stabilizability even
with an unconstrained gain matrix `K`. -/
theorem lemma_two_kronecker_kalman_obs_refutation :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 1], !![1, -1]]
    W₂ ∈ rowStochastic ℝ (Fin 2) ∧
      W₂.IsSymm ∧
      (∀ i j : Fin 2, 0 < W₂ i j) ∧
      W₂.supportDigraph = ⊤ ∧
      influenceDigraph W₂ = ⊤ ∧
      A.det ≠ 0 ∧
      (∀ v : Fin 2, A v v ≠ 0) ∧
      IsUnit (W₂ ⊗ₖ A).det ∧
      (∀ i : Fin 2, IsObservable A (C_loc i)) ∧
      IsObservable A (concatOutputMatrix C_loc) ∧
      IsStructurallyObservable ((influenceDigraph W₂).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) ∧
      ¬ IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc) ∧
      (∀ K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        ¬ (W₂ ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W₂ ⊗ₖ A)).IsSchurStable) := by
  intro W₂ A C_loc
  have hW_pos : ∀ i j : Fin 2, 0 < W₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W₂]
  have hW_stoch : W₂ ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hW_pos i j).le, fun i ↦ ?_⟩
    fin_cases i <;> simp [W₂, Fin.sum_univ_two] <;> norm_num
  have hW_symm : W₂.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₂]
  have hW_supp : W₂.supportDigraph = ⊤ := by
    ext i j
    simp [Matrix.supportDigraph_adj, hW_pos i j]
  have hW_inf : influenceDigraph W₂ = ⊤ := by
    ext i j
    simp [influenceDigraph_adj, (hW_pos j i).ne']
  have hAdet : A.det ≠ 0 := by
    simp [A]
  have hAdiag : ∀ v : Fin 2, A v v ≠ 0 := by
    intro v
    fin_cases v <;> simp [A]
  have hWdet : W₂.det = 1 / 2 := by
    rw [Matrix.det_fin_two]
    simp [W₂]
    norm_num
  have hWA_det : IsUnit (W₂ ⊗ₖ A).det := by
    rw [Matrix.det_kronecker, hWdet]
    have hAdet_eq : A.det = 8 := by
      simp [A]
      norm_num
    rw [hAdet_eq, Fintype.card_fin]
    norm_num
  have hlocal_obs : ∀ i : Fin 2, IsObservable A (C_loc i) := by
    intro i
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hk0 : (C_loc i *ᵥ x) 0 = 0 := by simpa using congr_fun (hx 0) 0
    have hk1 : (C_loc i *ᵥ (A *ᵥ x)) 0 = 0 := by
      simpa [pow_one, ← Matrix.mulVec_mulVec] using congr_fun (hx 1) 0
    fin_cases i <;>
      · simp only [C_loc, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.diagonal_apply, Fin.isValue] at hk0 hk1
        norm_num at hk0 hk1
        have hx0 : x 0 = 0 := by linarith
        have hx1 : x 1 = 0 := by linarith
        ext v; fin_cases v <;> simp [hx0, hx1]
  have hglob_obs : IsObservable A (concatOutputMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) (0, 0)
    have h1 := congr_fun (hx 0) (1, 0)
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, concatOutputMatrix_apply,
      C_loc, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext v; fin_cases v <;> simp [hx0, hx1]
  have hsobs :
      IsStructurallyObservable ((influenceDigraph W₂).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) := by
    refine isStructurallyObservable_of_isStructurallyFullRank_of_reachable ?_ ?_
    · refine isStructurallyFullRank_of_isReflexive (Digraph.isReflexive_iff.mpr fun ⟨i, v⟩ ↦ ?_)
      rw [Digraph.tensorProd_adj]
      exact ⟨by rw [hW_inf]; trivial, (influenceDigraph_adj A v v).mpr (hAdiag v)⟩
    · rintro ⟨i, v⟩
      refine ⟨(0, v), ?_, ReflTransGen.single ?_⟩
      · rw [sensedVertices_sharedMeasurementMatrix, Set.mem_ofPred_eq, mem_sensedVertices_iff]
        refine ⟨0, ?_⟩
        fin_cases v <;> simp [C_loc]
      · rw [Digraph.tensorProd_adj]
        exact ⟨by rw [hW_inf]; trivial, (influenceDigraph_adj A v v).mpr (hAdiag v)⟩
  let u : Fin 2 × Fin 2 → ℝ := Function.uncurry ![![1, -1], ![1, 1]]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congr_fun h0 (0, 0)
    simp [u, Function.uncurry_apply_pair] at hval
  have hWA_u : (W₂ ⊗ₖ A) *ᵥ u = (2 : ℝ) • u := by
    ext ⟨i, v⟩
    fin_cases i <;> fin_cases v <;>
      simp [u, W₂, A, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  have hDC_u : sharedMeasurementMatrix C_loc *ᵥ u = 0 := by
    ext ⟨i, v⟩
    fin_cases i <;> fin_cases v <;>
      simp [u, sharedMeasurementMatrix_def, blockDiag_apply, C_loc, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnot_obs : ¬ IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hall
    apply hu_ne
    apply hall
    intro k
    have hpow : ((W₂ ⊗ₖ A) ^ k) *ᵥ u = (2 ^ k : ℝ) • u := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec u, hWA_u, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm (2 : ℝ) (2 ^ k), ← pow_succ]
    rw [← Matrix.mulVec_mulVec u, hpow, Matrix.mulVec_smul, hDC_u, smul_zero]
  have hnot_stab : ∀ K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      ¬ (W₂ ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W₂ ⊗ₖ A)).IsSchurStable := by
    intro K hstab
    let Â : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      W₂ ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W₂ ⊗ₖ A)
    have hKDC : (K * sharedMeasurementMatrix C_loc * (W₂ ⊗ₖ A)) *ᵥ u = 0 := by
      rw [Matrix.mul_assoc K, ← Matrix.mulVec_mulVec u,
        ← Matrix.mulVec_mulVec u (sharedMeasurementMatrix C_loc), hWA_u, Matrix.mulVec_smul,
        hDC_u, smul_zero, Matrix.mulVec_zero]
    have hAu : Â *ᵥ u = (2 : ℝ) • u := by
      dsimp only [Â]
      rw [Matrix.sub_mulVec, hWA_u, hKDC, sub_zero]
    have hApow : ∀ k : ℕ, (Â ^ k) *ᵥ u = (2 ^ k : ℝ) • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec u, hAu, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm (2 : ℝ) (2 ^ k), ← pow_succ]
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ((Â ^ k) *ᵥ u) (0, 0)) Filter.atTop (𝓝 0) := by
      have hM : Filter.Tendsto (fun k : ℕ ↦ Â ^ k) Filter.atTop (𝓝 0) :=
        Matrix.isSchurStable_iff.mp hstab
      have hcont : Continuous fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ↦ (M *ᵥ u) (0, 0) :=
        by fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hM
    have hlim' : Filter.Tendsto (fun k : ℕ ↦ (2 ^ k : ℝ)) Filter.atTop (𝓝 0) :=
      hlim.congr fun k ↦ by simp [hApow k, u, Function.uncurry_apply_pair]
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k ↦ one_le_pow₀ (by norm_num)
    have hlt := (hlim'.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
    obtain ⟨k, hk⟩ := hlt
    linarith [hge k]
  exact ⟨hW_stoch, hW_symm, hW_pos, hW_supp, hW_inf, hAdet, hAdiag, hWA_det, hlocal_obs,
    hglob_obs, hsobs, hnot_obs, hnot_stab⟩

/-- Standing-hypothesis non-vacuity witness: the `2`-sensor, `2`-state distributed system
`(W₂, A, C_loc)` with `W₂ = !![3/4, 1/4; 1/4, 3/4]`, `A = 10 • 1`, `C₀ = !![1, 0]`, `C₁ = !![0, 1]`
satisfies row-stochasticity, symmetry, strict positivity, strong connectivity, invertible `A` with
nonzero diagonals, invertible `W₂ ⊗ₖ A`, centralized observability, Kronecker structural
observability, and genuine Kalman observability of `(W₂ ⊗ₖ A, sharedMeasurementMatrix C_loc)`. -/
theorem lemma_two_hypotheses_nonvacuous :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    W₂ ∈ rowStochastic ℝ (Fin 2) ∧
      W₂.IsSymm ∧
      (∀ i j : Fin 2, 0 < W₂ i j) ∧
      W₂.supportDigraph = ⊤ ∧
      influenceDigraph W₂ = ⊤ ∧
      A.det ≠ 0 ∧
      (∀ v : Fin 2, A v v ≠ 0) ∧
      IsUnit (W₂ ⊗ₖ A).det ∧
      IsObservable A (concatOutputMatrix C_loc) ∧
      IsStructurallyObservable (influenceDigraph A) (concatOutputMatrix C_loc) ∧
      IsStructurallyObservable ((influenceDigraph W₂).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) ∧
      IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  intro W₂ A C_loc
  have hW_pos : ∀ i j : Fin 2, 0 < W₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W₂]
  have hW_stoch : W₂ ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hW_pos i j).le, fun i ↦ ?_⟩
    fin_cases i <;> simp [W₂, Fin.sum_univ_two] <;> norm_num
  have hW_symm : W₂.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₂]
  have hW_supp : W₂.supportDigraph = ⊤ := by
    ext i j
    simp [Matrix.supportDigraph_adj, hW_pos i j]
  have hW_inf : influenceDigraph W₂ = ⊤ := by
    ext i j
    simp [influenceDigraph_adj, (hW_pos j i).ne']
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hAdiag : ∀ v : Fin 2, A v v ≠ 0 := by
    intro v
    fin_cases v <;> simp [A]
  have hWdet : W₂.det = 1 / 2 := by
    rw [Matrix.det_fin_two]
    simp [W₂]
    norm_num
  have hWA_det : IsUnit (W₂ ⊗ₖ A).det := by
    rw [Matrix.det_kronecker, hWdet, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hglob_obs : IsObservable A (concatOutputMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) (0, 0)
    have h1 := congr_fun (hx 0) (1, 0)
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, concatOutputMatrix_apply,
      C_loc, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext v; fin_cases v <;> simp [hx0, hx1]
  have hA_sobs : IsStructurallyObservable (influenceDigraph A) (concatOutputMatrix C_loc) := by
    refine isStructurallyObservable_of_isStructurallyFullRank_of_reachable
      (isStructurallyFullRank_influenceDigraph_of_diag_ne_zero hAdiag) fun v ↦ ?_
    refine ⟨v, ?_, .refl⟩
    rw [mem_sensedVertices_iff]
    fin_cases v
    · exact ⟨(0, 0), by simp [C_loc]⟩
    · exact ⟨(1, 0), by simp [C_loc]⟩
  have hK_sobs :
      IsStructurallyObservable ((influenceDigraph W₂).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) := by
    refine isStructurallyObservable_of_isStructurallyFullRank_of_reachable ?_ ?_
    · refine isStructurallyFullRank_of_isReflexive (Digraph.isReflexive_iff.mpr fun ⟨i, v⟩ ↦ ?_)
      rw [Digraph.tensorProd_adj]
      exact ⟨by rw [hW_inf]; trivial, (influenceDigraph_adj A v v).mpr (hAdiag v)⟩
    · rintro ⟨i, v⟩
      refine ⟨(v, v), ?_, ReflTransGen.single ?_⟩
      · rw [sensedVertices_sharedMeasurementMatrix, Set.mem_ofPred_eq, mem_sensedVertices_iff]
        refine ⟨0, ?_⟩
        fin_cases v <;> simp [C_loc]
      · rw [Digraph.tensorProd_adj]
        exact ⟨by rw [hW_inf]; trivial, (influenceDigraph_adj A v v).mpr (hAdiag v)⟩
  have hK_obs : IsObservable (W₂ ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h00 : (sharedMeasurementMatrix C_loc *ᵥ x) (0, 0) = 0 := by
      simpa using congr_fun (hx 0) (0, 0)
    have h01 : (sharedMeasurementMatrix C_loc *ᵥ x) (1, 1) = 0 := by
      simpa using congr_fun (hx 0) (1, 1)
    have h10 : (sharedMeasurementMatrix C_loc *ᵥ ((W₂ ⊗ₖ A) *ᵥ x)) (0, 0) = 0 := by
      simpa [pow_one, ← Matrix.mulVec_mulVec] using congr_fun (hx 1) (0, 0)
    have h11 : (sharedMeasurementMatrix C_loc *ᵥ ((W₂ ⊗ₖ A) *ᵥ x)) (1, 1) = 0 := by
      simpa [pow_one, ← Matrix.mulVec_mulVec] using congr_fun (hx 1) (1, 1)
    simp only [sharedMeasurementMatrix_def, blockDiag_apply, C_loc, W₂, A,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have hx00 : x (0, 0) = 0 := by linarith
    have hx11 : x (1, 1) = 0 := by linarith
    have hx10 : x (1, 0) = 0 := by linarith
    have hx01 : x (0, 1) = 0 := by linarith
    ext ⟨i, v⟩
    fin_cases i <;> fin_cases v <;> simp [hx00, hx11, hx10, hx01]
  exact ⟨hW_stoch, hW_symm, hW_pos, hW_supp, hW_inf, hAdet, hAdiag, hWA_det, hglob_obs,
    hA_sobs, hK_sobs, hK_obs⟩

private lemma quartic_coeff_bounds_of_norm_le {R : ℝ} (hR : 0 ≤ R) {c₃ c₂ c₁ c₀ : ℝ}
    {Mℂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hchar : Mℂ.charpoly =
      Polynomial.X ^ 4 + Polynomial.C (c₃ : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C (c₂ : ℂ) * Polynomial.X ^ 2 + Polynomial.C (c₁ : ℂ) * Polynomial.X +
        Polynomial.C (c₀ : ℂ))
    (hroots : ∀ μ ∈ Mℂ.charpoly.roots, ‖μ‖ ≤ R) :
    |c₃| ≤ 4 * R ∧ |c₂| ≤ 6 * R ^ 2 ∧ |c₁| ≤ 4 * R ^ 3 ∧ |c₀| ≤ R ^ 4 := by
  have hcoeff : ∀ (d₃ d₂ d₁ d₀ : ℂ) (k : Fin 4),
      (Polynomial.X ^ 4 + Polynomial.C d₃ * Polynomial.X ^ 3 + Polynomial.C d₂ * Polynomial.X ^ 2 +
        Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀).coeff k = ![d₀, d₁, d₂, d₃] k := by
    intro d₃ d₂ d₁ d₀ k; fin_cases k <;> simp
  have hsplits : Mℂ.charpoly.Splits := by
    simpa using IsAlgClosed.splits_domain (k := ℂ) (f := RingHom.id ℂ) Mℂ.charpoly
  have hcard : Mℂ.charpoly.roots.card = 4 := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hprod_roots : Mℂ.charpoly = (Mℂ.charpoly.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
    hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic Mℂ)
  have hlen : Mℂ.charpoly.roots.toList.length = 4 := by
    rw [Multiset.length_toList, hcard]
  obtain ⟨μ₀, l₁, hl₀⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨μ₁, l₂, hl₁⟩ := List.length_eq_succ_iff.mp hl₀.2
  obtain ⟨μ₂, l₃, hl₂⟩ := List.length_eq_succ_iff.mp hl₁.2
  obtain ⟨μ₃, l₄, hl₃⟩ := List.length_eq_succ_iff.mp hl₂.2
  have hl₄ : l₄ = [] := List.length_eq_zero_iff.mp hl₃.2
  have hlist : Mℂ.charpoly.roots.toList = [μ₀, μ₁, μ₂, μ₃] := by
    rw [← hl₀.1, ← hl₁.1, ← hl₂.1, ← hl₃.1, hl₄]
  have hmult : Mℂ.charpoly.roots = {μ₀, μ₁, μ₂, μ₃} := by
    rw [← Multiset.coe_toList Mℂ.charpoly.roots, hlist]; rfl
  have hμ₀ : ‖μ₀‖ ≤ R := hroots μ₀ (by simp [hmult])
  have hμ₁ : ‖μ₁‖ ≤ R := hroots μ₁ (by simp [hmult])
  have hμ₂ : ‖μ₂‖ ≤ R := hroots μ₂ (by simp [hmult])
  have hμ₃ : ‖μ₃‖ ≤ R := hroots μ₃ (by simp [hmult])
  have hfac_expand :
      Mℂ.charpoly =
        Polynomial.X ^ 4 + Polynomial.C (-(μ₀ + μ₁ + μ₂ + μ₃)) * Polynomial.X ^ 3 +
          Polynomial.C (μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃) *
            Polynomial.X ^ 2 +
          Polynomial.C (-(μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃ + μ₀ * μ₂ * μ₃ + μ₁ * μ₂ * μ₃)) *
            Polynomial.X +
          Polynomial.C (μ₀ * μ₁ * μ₂ * μ₃) := by
    have hfac : Mℂ.charpoly =
        (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) *
          (Polynomial.X - Polynomial.C μ₂) * (Polynomial.X - Polynomial.C μ₃) := by
      rw [hprod_roots, hmult]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]
    rw [hfac]
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have heq : ∀ k : Fin 4,
      ![(c₀ : ℂ), (c₁ : ℂ), (c₂ : ℂ), (c₃ : ℂ)] k =
        ![μ₀ * μ₁ * μ₂ * μ₃,
          -(μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃ + μ₀ * μ₂ * μ₃ + μ₁ * μ₂ * μ₃),
          μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃,
          -(μ₀ + μ₁ + μ₂ + μ₃)] k := by
    intro k
    have hk := congrArg (fun p ↦ p.coeff (k : ℕ)) (hchar.symm.trans hfac_expand)
    simpa only [hcoeff] using hk
  have hc₃_eq : (c₃ : ℂ) = -(μ₀ + μ₁ + μ₂ + μ₃) := heq 3
  have hc₂_eq : (c₂ : ℂ) = μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃ := heq 2
  have hc₁_eq : (c₁ : ℂ) = -(μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃ + μ₀ * μ₂ * μ₃ + μ₁ * μ₂ * μ₃) :=
    heq 1
  have hc₀_eq : (c₀ : ℂ) = μ₀ * μ₁ * μ₂ * μ₃ := heq 0
  have hprod2_le : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R → ‖z₁ * z₂‖ ≤ R ^ 2 := fun z₁ z₂ h1 h2 ↦ by
    rw [norm_mul, sq]; exact mul_le_mul h1 h2 (norm_nonneg z₂) hR
  have hprod3_le : ∀ z₁ z₂ z₃ : ℂ,
      ‖z₁‖ ≤ R → ‖z₂‖ ≤ R → ‖z₃‖ ≤ R → ‖z₁ * z₂ * z₃‖ ≤ R ^ 3 :=
    fun z₁ z₂ z₃ h1 h2 h3 ↦ by
      rw [norm_mul, show R ^ 3 = R ^ 2 * R by ring]
      exact mul_le_mul (hprod2_le z₁ z₂ h1 h2) h3 (norm_nonneg z₃) (sq_nonneg R)
  have hc₃_abs : |c₃| ≤ 4 * R := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc₃_eq, norm_neg]
    calc ‖μ₀ + μ₁ + μ₂ + μ₃‖
      _ ≤ ‖μ₀ + μ₁ + μ₂‖ + ‖μ₃‖ := norm_add_le _ _
      _ ≤ ‖μ₀ + μ₁‖ + ‖μ₂‖ + ‖μ₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖μ₀‖ + ‖μ₁‖ + ‖μ₂‖ + ‖μ₃‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * R := by linarith
  have hc₂_abs : |c₂| ≤ 6 * R ^ 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc₂_eq]
    calc ‖μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃‖
      _ ≤ ‖μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂ + μ₁ * μ₃‖ + ‖μ₂ * μ₃‖ := norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃ + μ₁ * μ₂‖ + ‖μ₁ * μ₃‖ + ‖μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁ + μ₀ * μ₂ + μ₀ * μ₃‖ + ‖μ₁ * μ₂‖ + ‖μ₁ * μ₃‖ + ‖μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁ + μ₀ * μ₂‖ + ‖μ₀ * μ₃‖ + ‖μ₁ * μ₂‖ + ‖μ₁ * μ₃‖ + ‖μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁‖ + ‖μ₀ * μ₂‖ + ‖μ₀ * μ₃‖ + ‖μ₁ * μ₂‖ + ‖μ₁ * μ₃‖ + ‖μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ 6 * R ^ 2 := by
        linarith [hprod2_le μ₀ μ₁ hμ₀ hμ₁, hprod2_le μ₀ μ₂ hμ₀ hμ₂, hprod2_le μ₀ μ₃ hμ₀ hμ₃,
          hprod2_le μ₁ μ₂ hμ₁ hμ₂, hprod2_le μ₁ μ₃ hμ₁ hμ₃, hprod2_le μ₂ μ₃ hμ₂ hμ₃]
  have hc₁_abs : |c₁| ≤ 4 * R ^ 3 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc₁_eq, norm_neg]
    calc ‖μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃ + μ₀ * μ₂ * μ₃ + μ₁ * μ₂ * μ₃‖
      _ ≤ ‖μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃ + μ₀ * μ₂ * μ₃‖ + ‖μ₁ * μ₂ * μ₃‖ := norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁ * μ₂ + μ₀ * μ₁ * μ₃‖ + ‖μ₀ * μ₂ * μ₃‖ + ‖μ₁ * μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ ‖μ₀ * μ₁ * μ₂‖ + ‖μ₀ * μ₁ * μ₃‖ + ‖μ₀ * μ₂ * μ₃‖ + ‖μ₁ * μ₂ * μ₃‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ 4 * R ^ 3 := by
        linarith [hprod3_le μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂, hprod3_le μ₀ μ₁ μ₃ hμ₀ hμ₁ hμ₃,
          hprod3_le μ₀ μ₂ μ₃ hμ₀ hμ₂ hμ₃, hprod3_le μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃]
  have hc₀_abs : |c₀| ≤ R ^ 4 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc₀_eq, norm_mul]
    rw [show R ^ 4 = R ^ 3 * R by ring]
    exact mul_le_mul (hprod3_le μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂) hμ₃ (norm_nonneg μ₃) (pow_nonneg hR 3)
  exact ⟨hc₃_abs, hc₂_abs, hc₁_abs, hc₀_abs⟩

private lemma block2x2_char_det_eq (a b c d t : ℝ) :
    (Matrix.scalar (Fin 4) t -
      !![15 / 2 * a, 0, 5 / 2 * a, 0;
         15 / 2 * b, 15 / 2, 5 / 2 * b, 5 / 2;
         5 / 2, 5 / 2 * c, 15 / 2, 15 / 2 * c;
         0, 5 / 2 * d, 0, 15 / 2 * d]).det =
      t ^ 4 + (-15 / 2 * (a + d + 2)) * t ^ 3 +
        (25 / 4 * (9 * a * d + 17 * a + 17 * d + 9 - b * c)) * t ^ 2 +
        (-375 * (2 * a * d + a + d)) * t + 2500 * a * d := by
  rw [Matrix.det_fin_four]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_num
  ring

/-- On the Kalman-observable instance `(W₂, A, C_loc)` from `lemma_two_hypotheses_nonvacuous`,
every block-diagonal feedback gain `K_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` produces a
closed-loop error transition matrix `Â` having at least one complex eigenvalue with `3 < ‖μ‖`. -/
theorem lemma_two_blockDiag_exists_eig_gt_three
    (K_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    let Âℂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (errorTransitionMatrix W₂ A C_loc K_loc).map Complex.ofRealHom
    ∃ μ : ℂ, μ ∈ spectrum ℂ Âℂ ∧ 3 < ‖μ‖ := by
  intro W₂ A C_loc Âℂ
  by_contra hnot
  push Not at hnot
  let a : ℝ := 1 - K_loc 0 0 0
  let b : ℝ := -K_loc 0 1 0
  let c : ℝ := -K_loc 1 0 1
  let d : ℝ := 1 - K_loc 1 1 1
  let c₃ : ℝ := -15 / 2 * (a + d + 2)
  let c₂ : ℝ := 25 / 4 * (9 * a * d + 17 * a + 17 * d + 9 - b * c)
  let c₁ : ℝ := -375 * (2 * a * d + a + d)
  let c₀ : ℝ := 2500 * a * d
  let Â := errorTransitionMatrix W₂ A C_loc K_loc
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let M : Matrix (Fin 4) (Fin 4) ℝ := Â.reindex e e
  have hM_eq : M =
      !![15 / 2 * a, 0, 5 / 2 * a, 0;
         15 / 2 * b, 15 / 2, 5 / 2 * b, 5 / 2;
         5 / 2, 5 / 2 * c, 15 / 2, 15 / 2 * c;
         0, 5 / 2 * d, 0, 15 / 2 * d] := by
    ext i j
    dsimp only [M, Â]
    rw [Matrix.reindex_apply]
    have h0 : e.symm (0 : Fin 4) = (0, 0) := by decide
    have h1 : e.symm (1 : Fin 4) = (0, 1) := by decide
    have h2 : e.symm (2 : Fin 4) = (1, 0) := by decide
    have h3 : e.symm (3 : Fin 4) = (1, 1) := by decide
    fin_cases i <;> fin_cases j <;>
      simp [h0, h1, h2, h3, errorTransitionMatrix_apply, W₂, A, C_loc, a, b, c, d,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
      ring
  have hchar : M.charpoly =
      Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, hM_eq, block2x2_char_det_eq]
    simp [c₃, c₂, c₁, c₀]
  let Mℂ : Matrix (Fin 4) (Fin 4) ℂ := M.map Complex.ofRealHom
  have hcharℂ_eq : Mℂ.charpoly = Âℂ.charpoly := by
    have hMℂ_eq : Mℂ = Âℂ.reindex e e := by ext i j; rfl
    rw [hMℂ_eq, Matrix.charpoly_reindex]
  have hcharℂ : Mℂ.charpoly =
      Polynomial.X ^ 4 + Polynomial.C (c₃ : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C (c₂ : ℂ) * Polynomial.X ^ 2 + Polynomial.C (c₁ : ℂ) * Polynomial.X +
        Polynomial.C (c₀ : ℂ) := by
    dsimp only [Mℂ]
    rw [Matrix.charpoly_map, hchar]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rfl
  have hroot_le : ∀ μ ∈ Mℂ.charpoly.roots, ‖μ‖ ≤ 3 := by
    intro μ hμ
    apply hnot μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hcharℂ_eq, Polynomial.IsRoot]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic Mℂ).ne_zero).mp hμ
  obtain ⟨hc₃_abs, _, hc₁_abs, hc₀_abs⟩ :=
    quartic_coeff_bounds_of_norm_le (R := 3) (by norm_num) hcharℂ hroot_le
  rcases abs_le.mp hc₃_abs with ⟨hc₃_lo, _⟩
  rcases abs_le.mp hc₁_abs with ⟨_, hc₁_hi⟩
  rcases abs_le.mp hc₀_abs with ⟨_, hc₀_hi⟩
  dsimp only [c₃] at hc₃_lo
  dsimp only [c₁] at hc₁_hi
  dsimp only [c₀] at hc₀_hi
  linarith

/-- On the exact non-vacuous `(W₂, A, C_loc)` instance from `lemma_two_hypotheses_nonvacuous`
(where `(W₂ ⊗ₖ A, sharedMeasurementMatrix C_loc)` is Kalman observable, so an unconstrained `K`
exists), no block-diagonal gain `K = blockDiag K_loc` Schur-stabilizes the error
transition matrix `errorTransitionMatrix W₂ A C_loc K_loc`. -/
theorem lemma_two_blockDiag_not_schurStabilizable :
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    ¬ ∃ K_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (errorTransitionMatrix W₂ A C_loc K_loc).IsSchurStable := by
  intro W₂ A C_loc ⟨K_loc, hstab⟩
  obtain ⟨μ, hμ, hnorm⟩ := lemma_two_blockDiag_exists_eig_gt_three K_loc
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hstab μ hμ
  linarith

end LemmaTwoKroneckerAndKalman

end Papers.arxiv_2505_01757
