module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina López Amado, Tassilo Schwarz, Yu
   Tian, Renaud Lambiotte, "Complex-Weighted Convolutional Networks: Provable Expressiveness via
   Complex Diffusion", arXiv:2511.13937 (v1), https://arxiv.org/abs/2511.13937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2511_13937.Defs
public import Papers.arxiv_2511_13937.BalancedGraphs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Monoid

/-!
# Complex Random Walk Steady-State Convergence

Formalization of Section 2.2 (Eqs. `(3)`–`(4)`) and Appendix A.1 (`\label{th:convergente-rw}`,
Proposition 2) of *Complex-Weighted Convolutional Networks: Provable Expressiveness via Complex
Diffusion* (`arXiv:2511.13937v1`).

## Main declarations

* `Papers.arxiv_2511_13937.ComplexWeightedGraph.magTransitionMatrix`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.stationaryDist`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.balancedSteadyState`: real magnitude transition
  matrix `M_{ij} = ‖W_{ij}‖ / q_i`, stationary distribution `π_j = q_j / (2m)`, and balanced
  steady-state vector `x̂`.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.transitionMatrix_eq_gauge_conj`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.transitionMatrix_pow_eq_gauge_conj`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.exp_neg_smul_rwLaplacian_eq_gauge_conj`: unitary
  diagonal gauge conjugation `P = Sᴴ M S`, `P^t = Sᴴ M^t S`, and
  `exp(-t L_rw) = Sᴴ exp(-t (I - M)) S`.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.isPrimitive_magTransitionMatrix`: primitivity of
  `M` for any connected complex-weighted graph that either has a nonzero self-loop or has a
  non-bipartite support graph.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.tendsto_magTransitionMatrix_pow`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.tendsto_exp_neg_smul_one_sub_magTransitionMatrix`:
  discrete and continuous Perron–Frobenius convergence of `M^t` and `exp(-t (I - M))` to `1 πᵀ`.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.hasDerivAt_complexRandomWalkSol`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.tendsto_complexRandomWalk_discrete`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.tendsto_complexRandomWalk_continuous`: solution of
  the continuous random-walk PDE and discrete/continuous steady-state convergence on structurally
  balanced non-bipartite graphs (Proposition 2).

## Source correspondence

* Section 2.2 (`main.tex:150-158`, Eqs. `(3)`–`(4)`): `hasDerivAt_complexRandomWalkSol`.
* Appendix A.1 (`main.tex:474-491`, Proposition `\label{th:convergente-rw}`, Eq. `(10)` /
  `\label{eq:steadystate}`): `magTransitionMatrix`, `stationaryDist`, `balancedSteadyState`,
  `transitionMatrix_eq_gauge_conj`, `transitionMatrix_pow_eq_gauge_conj`,
  `exp_neg_smul_rwLaplacian_eq_gauge_conj`, `isPrimitive_magTransitionMatrix`,
  `tendsto_magTransitionMatrix_pow`, `tendsto_exp_neg_smul_one_sub_magTransitionMatrix`,
  `tendsto_complexRandomWalk_discrete`, `tendsto_complexRandomWalk_continuous`.

## Formalization Notes

* In `main.tex:477`, under the column-vector evolution
  `Ẋ(t) = -L_rw X(t)` (`main.tex:152`) and edge-phase orientation
  `W_{uv} = |W_{uv}| exp(i (θ_{1,σ(v)} - θ_{1,σ(u)}))` (`main.tex:439-448`), one has
  `P = Sᴴ M S` with `S_{ii} = exp(i θ_{1,σ(i)})` and `(M^t)_{jk} → π_k = q_k / (2m)`, so the
  steady state is `x̂_j = exp(-i θ_{1,σ(j)}) (∑_k x₀(k) exp(i θ_{1,σ(k)}) q_k) / (2m)` (with
  `S`/`Sᴴ` swapped and `q_k` inside the `k`-sum rather than `q_j` outside as written in
  `main.tex:477`).
-/

public section

namespace Papers.arxiv_2511_13937

open Complex Matrix SimpleGraph Filter Topology
open scoped Matrix.Norms.Operator

namespace ComplexWeightedGraph

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Magnitude Transition Matrix, Stationary Distribution, and Balanced Steady State -/

/-- Real row-stochastic magnitude transition matrix `M_{ij} = ‖W_{ij}‖ / q_i`. -/
noncomputable def magTransitionMatrix (G : ComplexWeightedGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ‖G.W i j‖ / G.complexDegree i

lemma magTransitionMatrix_def (G : ComplexWeightedGraph V) :
    G.magTransitionMatrix = Matrix.of fun i j ↦ ‖G.W i j‖ / G.complexDegree i := by
  unfold magTransitionMatrix; rfl

@[simp] lemma magTransitionMatrix_apply (G : ComplexWeightedGraph V) (i j : V) :
    G.magTransitionMatrix i j = ‖G.W i j‖ / G.complexDegree i := by
  unfold magTransitionMatrix; rfl

lemma magTransitionMatrix_nonneg (G : ComplexWeightedGraph V) (i j : V) :
    0 ≤ G.magTransitionMatrix i j :=
  div_nonneg (norm_nonneg _) (G.complexDegree_nonneg i)

/-- Stationary distribution `π_j = q_j / (2m)` of the real magnitude random walk. -/
noncomputable def stationaryDist (G : ComplexWeightedGraph V) (j : V) : ℝ :=
  G.complexDegree j / G.totalDegree

lemma stationaryDist_def (G : ComplexWeightedGraph V) :
    G.stationaryDist = fun j ↦ G.complexDegree j / G.totalDegree := by
  unfold stationaryDist; rfl

@[simp] lemma stationaryDist_apply (G : ComplexWeightedGraph V) (j : V) :
    G.stationaryDist j = G.complexDegree j / G.totalDegree := by
  unfold stationaryDist; rfl

/-- Steady-state vector `x̂` of a column-vector complex random walk on a balanced non-bipartite
graph. -/
noncomputable def balancedSteadyState (G : ComplexWeightedGraph V) {l_p : ℕ} (hl : 0 < l_p)
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) (x₀ : V → ℂ) (j : V) : ℂ :=
  let _ : Nonempty (Fin l_p) := ⟨⟨0, hl⟩⟩
  Complex.exp (-Complex.I * (θ₁ (σ j) : ℂ)) *
    ((∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * (G.complexDegree k : ℂ)) /
      (G.totalDegree : ℂ))

lemma balancedSteadyState_def (G : ComplexWeightedGraph V) {l_p : ℕ} (hl : 0 < l_p)
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) (x₀ : V → ℂ) (j : V) :
    G.balancedSteadyState hl σ θ₁ x₀ j =
      Complex.exp (-Complex.I * (θ₁ (σ j) : ℂ)) *
        ((∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * (G.complexDegree k : ℂ)) /
          (G.totalDegree : ℂ)) := by
  unfold balancedSteadyState; rfl

@[simp] lemma balancedSteadyState_apply (G : ComplexWeightedGraph V) {l_p : ℕ} (hl : 0 < l_p)
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) (x₀ : V → ℂ) (j : V) :
    G.balancedSteadyState hl σ θ₁ x₀ j =
      Complex.exp (-Complex.I * (θ₁ (σ j) : ℂ)) *
        ((∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * (G.complexDegree k : ℂ)) /
          (G.totalDegree : ℂ)) := by
  unfold balancedSteadyState; rfl

end Definitions

/-! ### 2. Connectivity, Positive Degrees, and Perron Eigenvectors -/

section Connectivity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_ne_zero_of_isConnected_of_isNonBipartite
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite) (i : V) :
    ∃ j : V, G.W i j ≠ 0 := by
  rw [G.isConnected_iff] at hconn
  rw [G.isNonBipartite_iff] at hnb
  by_cases hnt : Nontrivial V
  · obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨p⟩ := hconn.preconnected i j
    cases p with
    | nil => exact absurd rfl hij
    | @cons _ v _ hadj _ => exact ⟨v, ((G.supportGraph_adj i v).mp hadj).2⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rcases hnb with ⟨v₀, hv₀⟩ | hnotbip
    · rw [Subsingleton.elim i v₀]; exact ⟨v₀, hv₀⟩
    · exfalso; apply hnotbip
      refine ⟨⟨fun _ ↦ 0, ?_⟩⟩
      intro u v hadj
      exact absurd (Subsingleton.elim u v) ((G.supportGraph_adj u v).mp hadj).1

lemma complexDegree_pos_of_isConnected_of_isNonBipartite
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite) (i : V) :
    0 < G.complexDegree i := by
  obtain ⟨j, hij⟩ := exists_ne_zero_of_isConnected_of_isNonBipartite hconn hnb i
  rw [complexDegree_def]
  exact lt_of_lt_of_le (norm_pos_iff.mpr hij)
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (G.W i k)) (Finset.mem_univ j))

lemma totalDegree_pos_of_isConnected_of_isNonBipartite [Nonempty V]
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite) :
    0 < G.totalDegree := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rw [totalDegree_def]
  exact lt_of_lt_of_le (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb i₀)
    (Finset.single_le_sum (fun k _ ↦ G.complexDegree_nonneg k) (Finset.mem_univ i₀))

lemma stationaryDist_pos_of_isConnected_of_isNonBipartite [Nonempty V]
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite) (j : V) :
    0 < G.stationaryDist j :=
  div_pos (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb j)
    (G.totalDegree_pos_of_isConnected_of_isNonBipartite hconn hnb)

private lemma magTransitionMatrix_mulVec_one {G : ComplexWeightedGraph V}
    (hdeg : ∀ i : V, G.complexDegree i ≠ 0) :
    G.magTransitionMatrix *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
  ext i
  simp only [mulVec, dotProduct, magTransitionMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_div, ← complexDegree_def, div_self (hdeg i)]

private lemma magTransitionMatrix_transpose_mulVec_stationaryDist {G : ComplexWeightedGraph V}
    (hdeg : ∀ i : V, G.complexDegree i ≠ 0) :
    G.magTransitionMatrixᵀ *ᵥ G.stationaryDist = (1 : ℝ) • G.stationaryDist := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, magTransitionMatrix_apply, stationaryDist_apply,
    Pi.smul_apply, smul_eq_mul, one_mul]
  have hterm : ∀ i : V,
      ‖G.W i j‖ / G.complexDegree i * (G.complexDegree i / G.totalDegree) =
        ‖G.W j i‖ / G.totalDegree := by
    intro i; rw [div_mul_div_cancel₀ (hdeg i), G.norm_apply_symm]
  simp_rw [hterm, ← Finset.sum_div, ← complexDegree_def]

private lemma stationaryDist_dotProduct_one {G : ComplexWeightedGraph V}
    (htot : G.totalDegree ≠ 0) :
    G.stationaryDist ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  simp only [dotProduct, stationaryDist_apply, mul_one]
  rw [← Finset.sum_div, ← totalDegree_def, div_self htot]

end Connectivity

/-! ### 3. Unitary Diagonal Gauge Conjugation -/

section Gauge

private noncomputable def gaugeMatrix {V : Type*} [DecidableEq V] {l_p : ℕ}
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) : Matrix V V ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ))

private lemma gaugeMatrix_conjTranspose {V : Type*} [DecidableEq V] {l_p : ℕ}
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) :
    (gaugeMatrix σ θ₁)ᴴ =
      Matrix.diagonal fun i ↦ Complex.exp (-Complex.I * (θ₁ (σ i) : ℂ)) := by
  ext i j; simp only [gaugeMatrix, conjTranspose_apply, diagonal_apply]
  split_ifs with hji hij hij
  · subst hij
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · simp

private lemma gaugeMatrix_mul_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {l_p : ℕ}
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) : gaugeMatrix σ θ₁ * (gaugeMatrix σ θ₁)ᴴ = 1 := by
  rw [gaugeMatrix_conjTranspose]; unfold gaugeMatrix; rw [Matrix.diagonal_mul_diagonal]
  ext i j; simp only [diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [← Complex.exp_add]; simp
  · rfl

private lemma gaugeMatrix_conjTranspose_mul {V : Type*} [Fintype V] [DecidableEq V] {l_p : ℕ}
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) : (gaugeMatrix σ θ₁)ᴴ * gaugeMatrix σ θ₁ = 1 := by
  rw [gaugeMatrix_conjTranspose]; unfold gaugeMatrix; rw [Matrix.diagonal_mul_diagonal]
  ext i j; simp only [diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [← Complex.exp_add]; simp
  · rfl

private lemma map_ofReal_pow {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (k : ℕ) : (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma exp_map_ofReal {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℝ) :
    NormedSpace.exp (B.map Complex.ofReal) = (NormedSpace.exp B).map Complex.ofReal := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hcont : Continuous (fun M : Matrix V V ℝ ↦ M.map Complex.ofReal) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hmap : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • B ^ n).map Complex.ofReal)
      ((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • B ^ n).map Complex.ofReal) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) B).hasSum.map
      (AddMonoidHom.mk' (fun M : Matrix V V ℝ ↦ M.map Complex.ofReal)
        (fun M₁ M₂ ↦ by ext i j; simp)) hcont
  have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • B ^ n).map Complex.ofReal) =
      (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (B.map Complex.ofReal) ^ n) := by
    funext n; rw [map_ofReal_pow]; ext i j; simp [Complex.real_smul]
  rw [heq] at hmap; exact hmap.tsum_eq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unitary diagonal gauge conjugation `P = Sᴴ M_ℂ S` for a gauge-covariant weight matrix. -/
theorem transitionMatrix_eq_gauge_conj {G : ComplexWeightedGraph V}
    (hdeg : ∀ k : V, G.complexDegree k ≠ 0) {l_p : ℕ} {σ : V → Fin l_p} {θ₁ : Fin l_p → ℝ}
    (hgauge : ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ))) :
    G.transitionMatrix =
      (Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)))ᴴ *
        G.magTransitionMatrix.map Complex.ofReal *
        Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)) := by
  change G.transitionMatrix =
    (gaugeMatrix σ θ₁)ᴴ * G.magTransitionMatrix.map Complex.ofReal * gaugeMatrix σ θ₁
  ext u v
  rw [G.transitionMatrix_apply hdeg u v, gaugeMatrix_conjTranspose, gaugeMatrix,
    Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [map_apply, magTransitionMatrix_apply, Complex.ofReal_div]
  by_cases hW : G.W u v = 0
  · simp [hW]
  · conv_lhs => rw [hgauge u v hW]
    have hexp :
        Complex.exp (-Complex.I * (θ₁ (σ u) : ℂ)) * Complex.exp (Complex.I * (θ₁ (σ v) : ℂ)) =
          Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring

/-- Discrete-time gauge conjugation `P^t = Sᴴ (M^t)_ℂ S`. -/
theorem transitionMatrix_pow_eq_gauge_conj {G : ComplexWeightedGraph V}
    (hdeg : ∀ k : V, G.complexDegree k ≠ 0) {l_p : ℕ} {σ : V → Fin l_p} {θ₁ : Fin l_p → ℝ}
    (hgauge : ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)))
    (t : ℕ) :
    G.transitionMatrix ^ t =
      (Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)))ᴴ *
        (G.magTransitionMatrix ^ t).map Complex.ofReal *
        Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)) := by
  change G.transitionMatrix ^ t =
    (gaugeMatrix σ θ₁)ᴴ * (G.magTransitionMatrix ^ t).map Complex.ofReal * gaugeMatrix σ θ₁
  rw [← map_ofReal_pow]
  set S := gaugeMatrix σ θ₁; set M := G.magTransitionMatrix.map Complex.ofReal
  have hP : G.transitionMatrix = Sᴴ * M * S := G.transitionMatrix_eq_gauge_conj hdeg hgauge
  rw [hP]
  induction t with
  | zero => simp only [pow_zero, Matrix.mul_one]; exact (gaugeMatrix_conjTranspose_mul σ θ₁).symm
  | succ t ih =>
    rw [pow_succ, ih, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc S (Sᴴ * M) S,
      ← Matrix.mul_assoc S Sᴴ M, gaugeMatrix_mul_conjTranspose σ θ₁, Matrix.one_mul,
      ← Matrix.mul_assoc (M ^ t) M S, ← pow_succ, ← Matrix.mul_assoc]

/-- Continuous-time gauge conjugation `exp(-t L_rw) = Sᴴ (exp(-t (I - M)))_ℂ S`. -/
theorem exp_neg_smul_rwLaplacian_eq_gauge_conj {G : ComplexWeightedGraph V}
    (hdeg : ∀ k : V, G.complexDegree k ≠ 0) {l_p : ℕ} {σ : V → Fin l_p} {θ₁ : Fin l_p → ℝ}
    (hgauge : ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)))
    (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • G.rwLaplacian) =
      (Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)))ᴴ *
        (NormedSpace.exp ((-t) • (1 - G.magTransitionMatrix))).map Complex.ofReal *
        Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)) := by
  change NormedSpace.exp ((-t : ℂ) • G.rwLaplacian) =
    (gaugeMatrix σ θ₁)ᴴ *
      (NormedSpace.exp ((-t) • (1 - G.magTransitionMatrix))).map Complex.ofReal *
      gaugeMatrix σ θ₁
  rw [← exp_map_ofReal]
  set S := gaugeMatrix σ θ₁
  set A := (-t : ℂ) • G.rwLaplacian
  set B := ((-t) • (1 - G.magTransitionMatrix)).map Complex.ofReal
  have hP : G.transitionMatrix = Sᴴ * G.magTransitionMatrix.map Complex.ofReal * S :=
    G.transitionMatrix_eq_gauge_conj hdeg hgauge
  have hA : A = Sᴴ * B * S := by
    have h1 : (1 : Matrix V V ℂ) = Sᴴ * (1 : Matrix V V ℂ) * S := by
      rw [Matrix.mul_one]; exact (gaugeMatrix_conjTranspose_mul σ θ₁).symm
    have hsub : (1 - G.magTransitionMatrix).map Complex.ofReal =
        (1 : Matrix V V ℂ) - G.magTransitionMatrix.map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hL : G.rwLaplacian = Sᴴ * (1 - G.magTransitionMatrix).map Complex.ofReal * S := by
      rw [rwLaplacian_def, hP, hsub]
      conv_lhs => rw [h1]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hB : B = (-t : ℂ) • (1 - G.magTransitionMatrix).map Complex.ofReal := by
      ext i j; simp [B]
    rw [show A = (-t : ℂ) • G.rwLaplacian from rfl, hL, hB, ← smul_mul_assoc, ← mul_smul_comm]
  have hsemi : SemiconjBy S A B := by
    unfold SemiconjBy
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gaugeMatrix_mul_conjTranspose σ θ₁,
      Matrix.one_mul]
  have hexp : S * NormedSpace.exp A = NormedSpace.exp B * S := hsemi.exp_right
  calc
    NormedSpace.exp A = (Sᴴ * S) * NormedSpace.exp A := by
      rw [gaugeMatrix_conjTranspose_mul σ θ₁, Matrix.one_mul]
    _ = Sᴴ * (NormedSpace.exp B * S) := by rw [Matrix.mul_assoc, hexp]
    _ = Sᴴ * NormedSpace.exp B * S := by rw [Matrix.mul_assoc]
end Gauge
/-! ### 4. Primitivity of the Magnitude Transition Matrix -/
section Primitivity

private lemma magTransitionMatrix_pos_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : ComplexWeightedGraph V} (hdeg : ∀ w : V, 0 < G.complexDegree w)
    {u v : V} (hW : G.W u v ≠ 0) :
    0 < G.magTransitionMatrix u v :=
  div_pos (norm_pos_iff.mpr hW) (hdeg u)

private lemma magTransitionMatrix_pow_add_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : ComplexWeightedGraph V} {a b : ℕ} {u v w : V}
    (ha : 0 < (G.magTransitionMatrix ^ a) u v) (hb : 0 < (G.magTransitionMatrix ^ b) v w) :
    0 < (G.magTransitionMatrix ^ (a + b)) u w := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos ha hb) ?_
  refine Finset.single_le_sum
    (f := fun x : V ↦ (G.magTransitionMatrix ^ a) u x * (G.magTransitionMatrix ^ b) x w)
    (fun x _ ↦ ?_) (Finset.mem_univ v)
  exact mul_nonneg (Matrix.pow_apply_nonneg G.magTransitionMatrix_nonneg a u x)
    (Matrix.pow_apply_nonneg G.magTransitionMatrix_nonneg b x w)

private lemma magTransitionMatrix_pow_walk_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : ComplexWeightedGraph V} (hdeg : ∀ w : V, 0 < G.complexDegree w)
    {u v : V} (p : G.supportGraph.Walk u v) :
    0 < (G.magTransitionMatrix ^ p.length) u v := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.length_cons hadj q, Nat.add_comm q.length 1]
    have hab : 0 < (G.magTransitionMatrix ^ 1) a b := by
      rw [pow_one]
      exact magTransitionMatrix_pos_of_ne_zero hdeg ((G.supportGraph_adj a b).mp hadj).2
    exact magTransitionMatrix_pow_add_pos hab ih

private lemma magTransitionMatrix_pow_nsmul_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : ComplexWeightedGraph V} {L : ℕ} {v : V}
    (hL : 0 < (G.magTransitionMatrix ^ L) v v) (r : ℕ) :
    0 < (G.magTransitionMatrix ^ (r * L)) v v := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul]; exact magTransitionMatrix_pow_add_pos ih hL

private lemma exists_odd_closed_walk_of_not_isBipartite {V : Type*} [Nonempty V]
    {H : SimpleGraph V} (hconn : H.Connected) (hnb : ¬ H.IsBipartite) :
    ∃ (v₀ : V) (c : H.Walk v₀ v₀), c.length % 2 = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_contra hall
  push Not at hall
  have hpar : ∀ (x : V) (p q : H.Walk v₀ x), p.length % 2 = q.length % 2 := by
    intro x p q
    have hc := hall v₀ (p.append q.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hc
    omega
  choose w _ using fun x : V ↦ (hconn.preconnected v₀ x).exists_isPath
  apply hnb
  refine ⟨⟨fun x ↦ ⟨(w x).length % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
  intro x y hadj heq
  have hp := hpar y ((w x).append (.cons hadj .nil)) (w y)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons hadj .nil,
    SimpleGraph.Walk.length_nil] at hp
  have hfin : (w x).length % 2 = (w y).length % 2 := congrArg Fin.val heq
  omega

/-- For a connected complex-weighted graph that either has a nonzero self-loop or has a
non-bipartite support graph, the real magnitude transition matrix `M` is primitive. -/
theorem isPrimitive_magTransitionMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite) :
    G.magTransitionMatrix.IsPrimitive := by
  have hdeg : ∀ w : V, 0 < G.complexDegree w :=
    G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb
  rw [G.isConnected_iff] at hconn; rw [G.isNonBipartite_iff] at hnb
  refine ⟨G.magTransitionMatrix_nonneg, ?_⟩
  set N := Fintype.card V
  rcases hnb with ⟨v₀, hv₀⟩ | hnotbip
  · refine ⟨2 * N + 1, by omega, fun i j ↦ ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_isPath i v₀
    obtain ⟨q, hq⟩ := hconn.exists_isPath v₀ j
    have hp_lt : p.length < N := hp.length_lt
    have hq_lt : q.length < N := hq.length_lt
    set r := 2 * N + 1 - (p.length + q.length)
    have hk : 2 * N + 1 = p.length + (r + q.length) := by omega
    have hloop1 : 0 < (G.magTransitionMatrix ^ 1) v₀ v₀ := by
      rw [pow_one]; exact magTransitionMatrix_pos_of_ne_zero hdeg hv₀
    have hloopr : 0 < (G.magTransitionMatrix ^ r) v₀ v₀ := by
      simpa using magTransitionMatrix_pow_nsmul_pos hloop1 r
    rw [hk]
    exact magTransitionMatrix_pow_add_pos (magTransitionMatrix_pow_walk_pos hdeg p)
      (magTransitionMatrix_pow_add_pos hloopr (magTransitionMatrix_pow_walk_pos hdeg q))
  · obtain ⟨v₀, c, hc_odd⟩ := exists_odd_closed_walk_of_not_isBipartite hconn hnotbip
    set L := c.length
    have hL_pos : 1 ≤ L := by omega
    have hloopL : 0 < (G.magTransitionMatrix ^ L) v₀ v₀ := magTransitionMatrix_pow_walk_pos hdeg c
    have hloop2 : 0 < (G.magTransitionMatrix ^ 2) v₀ v₀ := by
      cases c with
      | nil => simp [L] at hL_pos
      | @cons _ u₁ _ hadj _ =>
        have h1 : 0 < (G.magTransitionMatrix ^ 1) v₀ u₁ := by
          rw [pow_one]
          exact magTransitionMatrix_pos_of_ne_zero hdeg ((G.supportGraph_adj v₀ u₁).mp hadj).2
        have h2 : 0 < (G.magTransitionMatrix ^ 1) u₁ v₀ := by
          rw [pow_one]
          exact magTransitionMatrix_pos_of_ne_zero hdeg
            ((G.supportGraph_adj u₁ v₀).mp hadj.symm).2
        exact magTransitionMatrix_pow_add_pos h1 h2
    refine ⟨2 * N + L, by omega, fun i j ↦ ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_isPath i v₀
    obtain ⟨q, hq⟩ := hconn.exists_isPath v₀ j
    have hp_lt : p.length < N := hp.length_lt
    have hq_lt : q.length < N := hq.length_lt
    set s := 2 * N + L - (p.length + q.length)
    have hs_ge : L ≤ s := by omega
    obtain ⟨a, b, hs_eq⟩ : ∃ a b : ℕ, s = 2 * a + b * L := by
      rcases Nat.even_or_odd' s with ⟨m, hm | hm⟩
      · exact ⟨m, 0, by omega⟩
      · refine ⟨(s - L) / 2, 1, ?_⟩; omega
    have hk : 2 * N + L = p.length + ((a * 2 + b * L) + q.length) := by omega
    rw [hk]
    exact magTransitionMatrix_pow_add_pos (magTransitionMatrix_pow_walk_pos hdeg p)
      (magTransitionMatrix_pow_add_pos
        (magTransitionMatrix_pow_add_pos
          (magTransitionMatrix_pow_nsmul_pos hloop2 a)
          (magTransitionMatrix_pow_nsmul_pos hloopL b))
        (magTransitionMatrix_pow_walk_pos hdeg q))

end Primitivity

/-! ### 5. Discrete and Continuous Convergence of the Magnitude Transition Matrix -/

section MagConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete-time Perron–Frobenius convergence `M^t → 1 πᵀ` (`t → ∞`). -/
theorem tendsto_magTransitionMatrix_pow [Nonempty V] {G : ComplexWeightedGraph V}
    (hconn : G.IsConnected) (hnb : G.IsNonBipartite) :
    Filter.Tendsto (fun t : ℕ ↦ G.magTransitionMatrix ^ t)
      Filter.atTop (nhds (Matrix.vecMulVec (fun _ ↦ 1) G.stationaryDist)) := by
  have hprim := G.isPrimitive_magTransitionMatrix hconn hnb
  have hdeg : ∀ i : V, G.complexDegree i ≠ 0 :=
    fun i ↦ (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb i).ne'
  have htot : G.totalDegree ≠ 0 :=
    (G.totalDegree_pos_of_isConnected_of_isNonBipartite hconn hnb).ne'
  simpa using hprim.tendsto_pow_smul_vecMulVec zero_lt_one
    (fun _ ↦ zero_lt_one)
    (magTransitionMatrix_mulVec_one hdeg)
    (magTransitionMatrix_transpose_mulVec_stationaryDist hdeg)
    (stationaryDist_dotProduct_one htot)

private lemma exp_neg_smul_one_sub_eq_real_exp_smul (M : Matrix V V ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • (1 - M)) = Real.exp (-t) • NormedSpace.exp (t • M) := by
  have hsplit : (-t) • (1 - M) = (-t) • (1 : Matrix V V ℝ) + t • M := by
    ext i j; simp [sub_eq_add_neg]; ring
  have hcomm : Commute ((-t) • (1 : Matrix V V ℝ)) (t • M) :=
    ((Commute.one_left M).smul_left (-t)).smul_right t
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hid : NormedSpace.exp ((-t) • (1 : Matrix V V ℝ)) = Real.exp (-t) • (1 : Matrix V V ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum := ((NormedSpace.expSeries_summable' (𝕂 := ℝ) (-t)).hasSum.smul_const
      (1 : Matrix V V ℝ)).tsum_eq
    rw [← hsum]
    refine tsum_congr fun n ↦ ?_
    rw [smul_pow, one_pow, smul_smul]
    simp only [smul_eq_mul]
  rw [hid, smul_mul_assoc, one_mul]

/-- Continuous-time Perron–Frobenius convergence `exp(-t (I - M)) → 1 πᵀ` (`t → ∞`). -/
theorem tendsto_exp_neg_smul_one_sub_magTransitionMatrix [Nonempty V] {G : ComplexWeightedGraph V}
    (hconn : G.IsConnected) (hnb : G.IsNonBipartite) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • (1 - G.magTransitionMatrix)))
      Filter.atTop (nhds (Matrix.vecMulVec (fun _ ↦ 1) G.stationaryDist)) := by
  have hprim := G.isPrimitive_magTransitionMatrix hconn hnb
  have hdeg : ∀ i : V, G.complexDegree i ≠ 0 :=
    fun i ↦ (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb i).ne'
  have htot : G.totalDegree ≠ 0 :=
    (G.totalDegree_pos_of_isConnected_of_isNonBipartite hconn hnb).ne'
  obtain ⟨ρ, hρ, C, _, hexp, _⟩ := hprim.exists_norm_pow_sub_vecMulVec_le zero_lt_one
    (fun _ ↦ zero_lt_one)
    (magTransitionMatrix_mulVec_one hdeg)
    (magTransitionMatrix_transpose_mulVec_stationaryDist hdeg)
    (stationaryDist_dotProduct_one htot)
  set M := G.magTransitionMatrix
  set P0 := Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) G.stationaryDist
  set K := ‖1 - P0‖ + C
  have hall_k : ∀ k : ℕ, ‖M ^ k - P0‖ ≤ K * ρ ^ k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [pow_zero, mul_one, K]; linarith
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have h1 : ‖M ^ k - P0‖ ≤ C * ρ ^ k := by simpa using (hexp k hk1).1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg (1 - P0)]) (pow_nonneg hρ.1.le k))
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t) • (1 - M)) - P0‖ ≤ K * Real.exp (-((1 - ρ) * t)) := by
    intro t ht
    rw [exp_neg_smul_one_sub_eq_real_exp_smul M t]
    have hP0_eq : P0 = Real.exp (-t) • (Real.exp t • P0) := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have hseries1 : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • M ^ k) :=
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • M)).congr fun k ↦ by
        rw [smul_pow, smul_smul]
    have hseries2 : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) • P0) :=
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) t).smul_const P0
    have hexp_M : NormedSpace.exp (t • M) =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • M ^ k := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      refine tsum_congr fun k ↦ by rw [smul_pow, smul_smul]
    have hexp_P : Real.exp t • P0 =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • P0 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact ((NormedSpace.expSeries_summable' (𝕂 := ℝ) t).hasSum.smul_const P0).tsum_eq.symm
    have hdiff : Real.exp (-t) • NormedSpace.exp (t • M) - P0 =
        Real.exp (-t) • ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • (M ^ k - P0) := by
      conv_lhs => rw [hP0_eq]
      rw [← smul_sub, hexp_M, hexp_P, ← hseries1.tsum_sub hseries2]
      congr 1; refine tsum_congr fun k ↦ (smul_sub _ _ _).symm
    have hterm_le : ∀ k : ℕ,
        ‖((k.factorial : ℝ)⁻¹ * t ^ k) • (M ^ k - P0)‖ ≤
          K * ((k.factorial : ℝ)⁻¹ * (t * ρ) ^ k) := by
      intro k
      have hcoeff : 0 ≤ (k.factorial : ℝ)⁻¹ * t ^ k :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht k)
      rw [norm_smul, Real.norm_of_nonneg hcoeff]
      calc
        (k.factorial : ℝ)⁻¹ * t ^ k * ‖M ^ k - P0‖
          ≤ (k.factorial : ℝ)⁻¹ * t ^ k * (K * ρ ^ k) :=
            mul_le_mul_of_nonneg_left (hall_k k) hcoeff
        _ = K * ((k.factorial : ℝ)⁻¹ * (t * ρ) ^ k) := by rw [mul_pow]; ring
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹ * t ^ k) • (M ^ k - P0)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        ((NormedSpace.expSeries_summable' (𝕂 := ℝ) (t * ρ)).mul_left K)
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (-t) * ‖∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * t ^ k) • (M ^ k - P0)‖
        ≤ Real.exp (-t) * ∑' k : ℕ, ‖((k.factorial : ℝ)⁻¹ * t ^ k) • (M ^ k - P0)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) (Real.exp_pos _).le
      _ ≤ Real.exp (-t) * ∑' k : ℕ, K * ((k.factorial : ℝ)⁻¹ * (t * ρ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (hnorm_sum.tsum_le_tsum hterm_le
              ((NormedSpace.expSeries_summable' (𝕂 := ℝ) (t * ρ)).mul_left K))
            (Real.exp_pos _).le
      _ = K * (Real.exp (-t) * Real.exp (t * ρ)) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
          simp only [smul_eq_mul]; ring
      _ = K * Real.exp (-((1 - ρ) * t)) := by rw [← Real.exp_add]; congr 2; ring
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hlim_exp : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-((1 - ρ) * t)))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -((1 - ρ) * t)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h1ρ)
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hmul).const_mul K
  have hsub0 : Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • (1 - M)) - P0)
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbound t ht)
      hlim_exp
  simpa only [sub_add_cancel, zero_add] using hsub0.add (tendsto_const_nhds (x := P0))

end MagConvergence

/-! ### 6. Complex Random Walk PDE Solution and Proposition 2 Steady-State Limits -/

section RandomWalkLimits

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Analytical solution `X(t) = exp(-t L_rw) X₀` solves `Ẋ(t) = -L_rw X(t)`. -/
theorem hasDerivAt_complexRandomWalkSol (G : ComplexWeightedGraph V) {f : ℕ}
    (X₀ : Matrix V (Fin f) ℂ) :
    G.IsComplexRandomWalkPDE (G.complexRandomWalkSol X₀) := by
  rw [G.isComplexRandomWalkPDE_iff]
  intro t
  let Rlin : Matrix V V ℂ →ₗ[ℝ] Matrix V (Fin f) ℂ :=
    { toFun := fun M ↦ M * X₀
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ X₀
      map_smul' := fun c M ↦ Matrix.smul_mul c M X₀ }
  let R : Matrix V V ℂ →L[ℝ] Matrix V (Fin f) ℂ :=
    { toLinearMap := Rlin
      cont := LinearMap.continuous_of_finiteDimensional Rlin }
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-G.rwLaplacian)))
      ((-G.rwLaplacian) * NormedSpace.exp (t • (-G.rwLaplacian))) t :=
    hasDerivAt_exp_smul_const' (-G.rwLaplacian) t
  have hcomp := R.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun u : ℝ ↦ R (NormedSpace.exp (u • (-G.rwLaplacian)))) _ t at hcomp
  have hfun : (fun u : ℝ ↦ R (NormedSpace.exp (u • (-G.rwLaplacian)))) =
      G.complexRandomWalkSol X₀ := by
    funext u
    have hu : (-u : ℂ) • G.rwLaplacian = u • (-G.rwLaplacian) := by ext i j; simp
    simp [R, Rlin, complexRandomWalkSol_def, hu]
  rw [hfun] at hcomp
  convert hcomp using 1
  have ht : (-t : ℂ) • G.rwLaplacian = t • (-G.rwLaplacian) := by ext i j; simp
  rw [complexRandomWalkSol_def, ht]
  exact (Matrix.mul_assoc (-G.rwLaplacian) (NormedSpace.exp (t • (-G.rwLaplacian))) X₀).symm

private lemma gauge_sandwich_mulVec_apply {l_p : ℕ} (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ)
    (B : Matrix V V ℝ) (x₀ : V → ℂ) (j : V) :
    (((Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)))ᴴ *
        B.map Complex.ofReal *
        Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ))) *ᵥ x₀) j =
      Complex.exp (-Complex.I * (θ₁ (σ j) : ℂ)) *
        ∑ k : V, (B j k : ℂ) * (Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * x₀ k) := by
  change (((gaugeMatrix σ θ₁)ᴴ * B.map Complex.ofReal * gaugeMatrix σ θ₁) *ᵥ x₀) j = _
  rw [gaugeMatrix_conjTranspose, gaugeMatrix]
  simp only [mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul, map_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma tendsto_gauge_sandwich_mulVec (G : ComplexWeightedGraph V) {l_p : ℕ} (hl : 0 < l_p)
    (σ : V → Fin l_p) (θ₁ : Fin l_p → ℝ) (x₀ : V → ℂ) (j : V)
    {ι : Type*} {l : Filter ι} {F : ι → Matrix V V ℝ}
    (hF : Filter.Tendsto F l (nhds (Matrix.vecMulVec (fun _ ↦ 1) G.stationaryDist))) :
    Filter.Tendsto
      (fun t ↦ (((Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ)))ᴴ *
        (F t).map Complex.ofReal *
        Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ₁ (σ i) : ℂ))) *ᵥ x₀) j)
      l (nhds (G.balancedSteadyState hl σ θ₁ x₀ j)) := by
  simp_rw [gauge_sandwich_mulVec_apply]
  have hsum : Filter.Tendsto
      (fun t ↦ ∑ k : V, ((F t j k : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * x₀ k))
      l (nhds (∑ k : V,
        ((Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) G.stationaryDist j k : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * x₀ k))) := by
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      have hentry : Filter.Tendsto (fun t ↦ F t j k) l
          (nhds (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) G.stationaryDist j k)) :=
        ((continuous_apply_apply j k).tendsto _).comp hF
      exact ((Complex.continuous_ofReal.tendsto _ |>.comp hentry).mul tendsto_const_nhds).add ih
  have hlim : ∑ k : V,
      ((Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) G.stationaryDist j k : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * x₀ k) =
      (∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * (G.complexDegree k : ℂ)) /
        (G.totalDegree : ℂ) := by
    simp only [vecMulVec_apply, one_mul, stationaryDist_apply, Complex.ofReal_div,
      div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [balancedSteadyState_apply, ← hlim]
  exact tendsto_const_nhds.mul hsum

/-- Discrete-time steady-state convergence of a complex random walk on a balanced non-bipartite
graph. -/
theorem tendsto_complexRandomWalk_discrete [Nonempty V] {G : ComplexWeightedGraph V}
    (hconn : G.IsConnected) (hnb : G.IsNonBipartite) {l_p : ℕ} (hl : 0 < l_p)
    {σ : V → Fin l_p} {θ₁ : Fin l_p → ℝ}
    (hgauge : ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)))
    (x₀ : V → ℂ) (j : V) :
    Filter.Tendsto (fun t : ℕ ↦ ((G.transitionMatrix ^ t) *ᵥ x₀) j)
      Filter.atTop (nhds (G.balancedSteadyState hl σ θ₁ x₀ j)) := by
  have hdeg : ∀ k : V, G.complexDegree k ≠ 0 :=
    fun k ↦ (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb k).ne'
  simp_rw [G.transitionMatrix_pow_eq_gauge_conj hdeg hgauge]
  exact tendsto_gauge_sandwich_mulVec G hl σ θ₁ x₀ j (G.tendsto_magTransitionMatrix_pow hconn hnb)

/-- Continuous-time steady-state convergence of a complex random walk on a balanced non-bipartite
graph. -/
theorem tendsto_complexRandomWalk_continuous [Nonempty V] {G : ComplexWeightedGraph V}
    (hconn : G.IsConnected) (hnb : G.IsNonBipartite) {l_p : ℕ} (hl : 0 < l_p)
    {σ : V → Fin l_p} {θ₁ : Fin l_p → ℝ}
    (hgauge : ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)))
    (x₀ : V → ℂ) (j : V) :
    Filter.Tendsto (fun t : ℝ ↦ ((NormedSpace.exp ((-t : ℂ) • G.rwLaplacian)) *ᵥ x₀) j)
      Filter.atTop (nhds (G.balancedSteadyState hl σ θ₁ x₀ j)) := by
  have hdeg : ∀ k : V, G.complexDegree k ≠ 0 :=
    fun k ↦ (G.complexDegree_pos_of_isConnected_of_isNonBipartite hconn hnb k).ne'
  simp_rw [G.exp_neg_smul_rwLaplacian_eq_gauge_conj hdeg hgauge]
  exact tendsto_gauge_sandwich_mulVec G hl σ θ₁ x₀ j
    (G.tendsto_exp_neg_smul_one_sub_magTransitionMatrix hconn hnb)

/-- Discrete-time steady-state convergence of a complex random walk directly from a balanced
partition `σ` (`Proposition 2`). -/
theorem tendsto_complexRandomWalk_discrete_of_isBalancedPartition [Nonempty V]
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite)
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hpart : G.IsBalancedPartition σ)
    (x₀ : V → ℂ) :
    ∃ θ₁ : Fin l_p → ℝ, θ₁ ⟨0, hl⟩ = 0 ∧
      ∀ j : V, Filter.Tendsto (fun t : ℕ ↦ ((G.transitionMatrix ^ t) *ᵥ x₀) j)
        Filter.atTop (nhds (G.balancedSteadyState hl σ θ₁ x₀ j)) := by
  obtain ⟨θ₁, hθ₀, hgauge⟩ := G.exists_partition_gauge_of_isBalancedPartition hl hconn hpart
  exact ⟨θ₁, hθ₀, fun j ↦ G.tendsto_complexRandomWalk_discrete hconn hnb hl hgauge x₀ j⟩

/-- Continuous-time steady-state convergence of a complex random walk directly from a balanced
partition `σ` (`Proposition 2`). -/
theorem tendsto_complexRandomWalk_continuous_of_isBalancedPartition [Nonempty V]
    {G : ComplexWeightedGraph V} (hconn : G.IsConnected) (hnb : G.IsNonBipartite)
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hpart : G.IsBalancedPartition σ)
    (x₀ : V → ℂ) :
    ∃ θ₁ : Fin l_p → ℝ, θ₁ ⟨0, hl⟩ = 0 ∧
      ∀ j : V, Filter.Tendsto
        (fun t : ℝ ↦ ((NormedSpace.exp ((-t : ℂ) • G.rwLaplacian)) *ᵥ x₀) j)
        Filter.atTop (nhds (G.balancedSteadyState hl σ θ₁ x₀ j)) := by
  obtain ⟨θ₁, hθ₀, hgauge⟩ := G.exists_partition_gauge_of_isBalancedPartition hl hconn hpart
  exact ⟨θ₁, hθ₀, fun j ↦ G.tendsto_complexRandomWalk_continuous hconn hnb hl hgauge x₀ j⟩

end RandomWalkLimits

end ComplexWeightedGraph

end Papers.arxiv_2511_13937
