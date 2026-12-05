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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Complex-Weighted Graphs, Random Walks, and CWCN Definitions

Core mathematical definitions for *Complex-Weighted Convolutional Networks: Provable Expressiveness
via Complex Diffusion* (`arXiv:2511.13937v1`): complex-weighted Hermitian graphs, degree,
transition, and random-walk Laplacian matrices, continuous and discrete complex random walks, path
phases and structural balance, CWCN layer operators, and Hermitian edge-weight neural predictors.

## Main declarations

* `Papers.arxiv_2511_13937.ComplexWeightedGraph`: Hermitian complex-weighted graph on a finite
  vertex type `V`.
* `Papers.arxiv_2511_13937.edgePhase`: principal phase in `[0, 2π)` of a complex number.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.degreeMatrix`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.transitionMatrix`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.rwLaplacian`: complex degree matrix `Q`,
  transition matrix `P = Q⁻¹ W`, and random-walk Laplacian `L_rw = I - P`.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.IsComplexRandomWalkPDE`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.complexRandomWalkSol`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.complexRandomWalkStep`: continuous-time and
  unit-step Euler discrete complex random walks.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.IsStructurallyBalanced`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.IsBalancedPartition`: cycle-phase structural
  balance and its partition conditions `(i)`–`(iii)`.
* `Papers.arxiv_2511_13937.ComplexWeightedGraph.cwcnDiffusionODE`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.cwcnLayerStep`: continuous and discrete CWCN
  dynamics.
* `Papers.arxiv_2511_13937.edgeWeightPredictor`,
  `Papers.arxiv_2511_13937.edgeWeightPredictorRaw`: Hermitian and raw edge-weight predictors.

## Source correspondence

* Section 2.2 (`main.tex:130-158`, Definitions 2–3, Eqs. `(3)`–`(4)`): `ComplexWeightedGraph`,
  `degreeMatrix`, `transitionMatrix`, `rwLaplacian`, `IsComplexRandomWalkPDE`,
  `complexRandomWalkSol`, `complexRandomWalkStep`.
* Section 4.1 (`main.tex:181-190`, Eqs. `(5)`–`(6)`): `cwcnDiffusionODE`, `cwcnLayerStep`.
* Section 4.2 (`main.tex:201-216`, Eq. (9)): `edgeWeightPredictor`, `edgeWeightPredictorRaw`.
* Appendix A.1 (`main.tex:391-468`, Notation, Definitions, Proposition 2):
  `edgePhase`, `walkRawPhase`, `walkPhase`, `IsStructurallyBalanced`, `IsBalancedPartition`.
-/

public section

namespace Papers.arxiv_2511_13937

open Complex Matrix SimpleGraph

/-! ### 1. Polar Phase in `[0, 2π)` -/

/-- Principal angle in `[0, 2π)` of a complex number `z`, shifting negative `Complex.arg z` by
`2π` so that `0 ≤ edgePhase z < 2π` and `‖z‖ * exp (I * edgePhase z) = z`. -/
noncomputable def edgePhase (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

lemma edgePhase_def (z : ℂ) :
    edgePhase z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by
  unfold edgePhase; rfl

@[simp]
lemma edgePhase_zero : edgePhase 0 = 0 := by
  simp [edgePhase]

@[simp]
lemma edgePhase_one : edgePhase 1 = 0 := by
  simp [edgePhase]

lemma edgePhase_nonneg (z : ℂ) : 0 ≤ edgePhase z := by
  unfold edgePhase
  split_ifs with h
  · exact h
  · have hgt := Complex.neg_pi_lt_arg z
    linarith [Real.pi_pos]

lemma edgePhase_lt_two_pi (z : ℂ) : edgePhase z < 2 * Real.pi := by
  unfold edgePhase
  split_ifs with h
  · have hle := Complex.arg_le_pi z
    linarith [Real.pi_pos]
  · push Not at h
    linarith

lemma exp_I_mul_edgePhase (z : ℂ) :
    Complex.exp (Complex.I * (edgePhase z : ℂ)) =
      Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  unfold edgePhase
  split_ifs with h
  · rfl
  · push_cast
    rw [mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * (2 * ↑Real.pi)) = 1 := by
      rw [show Complex.I * (2 * ↑Real.pi) = 2 * ↑Real.pi * Complex.I by ring]
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]

lemma norm_mul_exp_edgePhase (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (edgePhase z : ℂ)) = z := by
  rw [exp_I_mul_edgePhase, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma exp_I_mul_edgePhase_eq_div {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (edgePhase z : ℂ)) = z / (‖z‖ : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnorm, mul_comm]
  exact norm_mul_exp_edgePhase z

lemma exp_I_mul_edgePhase_conj {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (edgePhase (starRingEnd ℂ z) : ℂ)) =
      Complex.exp (-Complex.I * (edgePhase z : ℂ)) := by
  have hconj : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz
  rw [exp_I_mul_edgePhase_eq_div hconj, Complex.norm_conj]
  have hunit : Complex.exp (Complex.I * (edgePhase z : ℂ)) *
      Complex.exp (-Complex.I * (edgePhase z : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hinv : Complex.exp (-Complex.I * (edgePhase z : ℂ)) =
      (Complex.exp (Complex.I * (edgePhase z : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right hunit
  rw [hinv, exp_I_mul_edgePhase_eq_div hz, inv_div]
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [div_eq_div_iff hnorm hz]
  have hmul : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc
    starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := hmul
    _ = (‖z‖ : ℂ) * (‖z‖ : ℂ) := sq _

lemma edgePhase_ofReal_pos {r : ℝ} (hr : 0 < r) : edgePhase (r : ℂ) = 0 := by
  have harg : Complex.arg (r : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hr.le
  simp [edgePhase, harg]

/-! ### 2. Complex-Weighted Graphs & Diffusion Matrices -/

/-- A Hermitian complex-weighted graph `G = (V, E, W)` on a finite vertex set `V`. -/
@[ext]
structure ComplexWeightedGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Complex weight matrix `W ∈ ℂ^{V × V}` with `W_{ij}` assigned to directed edge `(v_i, v_j)`. -/
  W : Matrix V V ℂ
  /-- Hermitian symmetry `W = W^*` (`main.tex:137`). -/
  isHermitian : W.IsHermitian

namespace ComplexWeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma conjTranspose_eq (G : ComplexWeightedGraph V) : G.Wᴴ = G.W :=
  G.isHermitian

lemma apply_symm (G : ComplexWeightedGraph V) (i j : V) :
    starRingEnd ℂ (G.W j i) = G.W i j :=
  congrFun (congrFun G.isHermitian i) j

lemma norm_apply_symm (G : ComplexWeightedGraph V) (i j : V) :
    ‖G.W j i‖ = ‖G.W i j‖ := by
  rw [← Complex.norm_conj, G.apply_symm]

lemma apply_ne_zero_comm (G : ComplexWeightedGraph V) (i j : V) :
    G.W i j ≠ 0 ↔ G.W j i ≠ 0 := by
  constructor
  · intro h hji
    apply h
    rw [← G.apply_symm, hji, map_zero]
  · intro h hij
    apply h
    rw [← G.apply_symm, hij, map_zero]

/-- Underlying simple graph of off-diagonal nonzero weights (`u ≠ v` and `W_{uv} ≠ 0`). -/
def supportGraph (G : ComplexWeightedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.W u v ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (G.apply_ne_zero_comm _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma supportGraph_adj (G : ComplexWeightedGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ u ≠ v ∧ G.W u v ≠ 0 := by
  unfold supportGraph; rfl

/-- `G` is supported on an unweighted undirected graph `H` when every off-diagonal nonzero weight
corresponds to an edge of `H`. -/
@[expose] def SupportedOn (G : ComplexWeightedGraph V) (H : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → G.W u v ≠ 0 → H.Adj u v

@[simp]
lemma supportedOn_iff (G : ComplexWeightedGraph V) (H : SimpleGraph V) :
    G.SupportedOn H ↔ ∀ u v : V, u ≠ v → G.W u v ≠ 0 → H.Adj u v :=
  Iff.rfl

/-- `G` has exact off-diagonal support equal to `H`. -/
@[expose] def StrictlySupportedOn (G : ComplexWeightedGraph V) (H : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → (G.W u v ≠ 0 ↔ H.Adj u v)

@[simp]
lemma strictlySupportedOn_iff (G : ComplexWeightedGraph V) (H : SimpleGraph V) :
    G.StrictlySupportedOn H ↔ ∀ u v : V, u ≠ v → (G.W u v ≠ 0 ↔ H.Adj u v) :=
  Iff.rfl

/-- Standing connectivity assumption (`main.tex:136`). -/
@[expose] def IsConnected (G : ComplexWeightedGraph V) : Prop :=
  G.supportGraph.Connected

@[simp]
lemma isConnected_iff (G : ComplexWeightedGraph V) :
    G.IsConnected ↔ G.supportGraph.Connected :=
  Iff.rfl

/-- Non-bipartiteness condition (`main.tex:475`, `729`): either `G` has a nonzero self-loop or its
underlying support graph is not bipartite. -/
@[expose] def IsNonBipartite (G : ComplexWeightedGraph V) : Prop :=
  (∃ v : V, G.W v v ≠ 0) ∨ ¬ G.supportGraph.IsBipartite

@[simp]
lemma isNonBipartite_iff (G : ComplexWeightedGraph V) :
    G.IsNonBipartite ↔ (∃ v : V, G.W v v ≠ 0) ∨ ¬ G.supportGraph.IsBipartite :=
  Iff.rfl

/-- Complex degree `q_i = ∑_j ‖W_{ij}‖` (`main.tex:143`). -/
noncomputable def complexDegree (G : ComplexWeightedGraph V) (i : V) : ℝ :=
  ∑ j : V, ‖G.W i j‖

lemma complexDegree_def (G : ComplexWeightedGraph V) (i : V) :
    G.complexDegree i = ∑ j : V, ‖G.W i j‖ := by
  unfold complexDegree; rfl

lemma complexDegree_nonneg (G : ComplexWeightedGraph V) (i : V) :
    0 ≤ G.complexDegree i := by
  unfold complexDegree
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Total degree `2m = ∑_j q_j` (`main.tex:482`). -/
noncomputable def totalDegree (G : ComplexWeightedGraph V) : ℝ :=
  ∑ j : V, G.complexDegree j

lemma totalDegree_def (G : ComplexWeightedGraph V) :
    G.totalDegree = ∑ j : V, G.complexDegree j := by
  unfold totalDegree; rfl

lemma totalDegree_nonneg (G : ComplexWeightedGraph V) :
    0 ≤ G.totalDegree := by
  unfold totalDegree
  exact Finset.sum_nonneg fun _ _ ↦ G.complexDegree_nonneg _

/-- Complex degree diagonal matrix `Q = diag(q_i)` (`main.tex:143`). -/
noncomputable def degreeMatrix (G : ComplexWeightedGraph V) : Matrix V V ℂ :=
  Matrix.diagonal fun i ↦ (G.complexDegree i : ℂ)

lemma degreeMatrix_def (G : ComplexWeightedGraph V) :
    G.degreeMatrix = Matrix.diagonal fun i ↦ (G.complexDegree i : ℂ) := by
  unfold degreeMatrix; rfl

@[simp]
lemma degreeMatrix_apply (G : ComplexWeightedGraph V) (i j : V) :
    G.degreeMatrix i j = if i = j then (G.complexDegree i : ℂ) else 0 := by
  simp [degreeMatrix, Matrix.diagonal_apply]

/-- Complex transition matrix `P = Q⁻¹ W` (`main.tex:144`). -/
noncomputable def transitionMatrix (G : ComplexWeightedGraph V) : Matrix V V ℂ :=
  G.degreeMatrix⁻¹ * G.W

lemma transitionMatrix_def (G : ComplexWeightedGraph V) :
    G.transitionMatrix = G.degreeMatrix⁻¹ * G.W := by
  unfold transitionMatrix; rfl

lemma degreeMatrix_inv_eq_diagonal (G : ComplexWeightedGraph V)
    (hdeg : ∀ i : V, G.complexDegree i ≠ 0) :
    G.degreeMatrix⁻¹ = Matrix.diagonal fun i ↦ ((G.complexDegree i : ℂ))⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [degreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hdeg i))
  · rfl

lemma transitionMatrix_apply (G : ComplexWeightedGraph V)
    (hdeg : ∀ k : V, G.complexDegree k ≠ 0) (i j : V) :
    G.transitionMatrix i j = G.W i j / (G.complexDegree i : ℂ) := by
  rw [transitionMatrix_def, G.degreeMatrix_inv_eq_diagonal hdeg, Matrix.diagonal_mul]
  simp [div_eq_inv_mul]

/-- Complex random-walk Laplacian `L_rw = I - P` (`main.tex:145`). -/
noncomputable def rwLaplacian (G : ComplexWeightedGraph V) : Matrix V V ℂ :=
  1 - G.transitionMatrix

lemma rwLaplacian_def (G : ComplexWeightedGraph V) :
    G.rwLaplacian = 1 - G.transitionMatrix := by
  unfold rwLaplacian; rfl

/-! ### 3. Continuous and Discrete Complex Random Walks -/

/-- Continuous-time complex random walk PDE `Ẋ(t) = -L_rw X(t)`. -/
@[expose] noncomputable def IsComplexRandomWalkPDE (G : ComplexWeightedGraph V) {f : ℕ}
    (X : ℝ → Matrix V (Fin f) ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt X (-G.rwLaplacian * X t) t

@[simp]
lemma isComplexRandomWalkPDE_iff (G : ComplexWeightedGraph V) {f : ℕ}
    (X : ℝ → Matrix V (Fin f) ℂ) :
    G.IsComplexRandomWalkPDE X ↔ ∀ t : ℝ, HasDerivAt X (-G.rwLaplacian * X t) t :=
  Iff.rfl

/-- Analytical solution `X(t) = exp(-t L_rw) X(0)` of the continuous complex random walk PDE. -/
noncomputable def complexRandomWalkSol (G : ComplexWeightedGraph V) {f : ℕ}
    (X₀ : Matrix V (Fin f) ℂ) (t : ℝ) : Matrix V (Fin f) ℂ :=
  NormedSpace.exp ((-t : ℂ) • G.rwLaplacian) * X₀

lemma complexRandomWalkSol_def (G : ComplexWeightedGraph V) {f : ℕ}
    (X₀ : Matrix V (Fin f) ℂ) (t : ℝ) :
    G.complexRandomWalkSol X₀ t = NormedSpace.exp ((-t : ℂ) • G.rwLaplacian) * X₀ := by
  unfold complexRandomWalkSol; rfl

@[simp]
lemma complexRandomWalkSol_zero (G : ComplexWeightedGraph V) {f : ℕ}
    (X₀ : Matrix V (Fin f) ℂ) :
    G.complexRandomWalkSol X₀ 0 = X₀ := by
  simp [complexRandomWalkSol]

/-- Unit-timestep Euler discretization `X(t+1) = (I - L_rw) X(t) = P X(t)` of the complex random
walk. -/
noncomputable def complexRandomWalkStep (G : ComplexWeightedGraph V) {f : ℕ}
    (X : Matrix V (Fin f) ℂ) : Matrix V (Fin f) ℂ :=
  G.transitionMatrix * X

lemma complexRandomWalkStep_def (G : ComplexWeightedGraph V) {f : ℕ}
    (X : Matrix V (Fin f) ℂ) :
    G.complexRandomWalkStep X = G.transitionMatrix * X := by
  unfold complexRandomWalkStep; rfl

lemma one_sub_rwLaplacian_mul (G : ComplexWeightedGraph V) {f : ℕ}
    (X : Matrix V (Fin f) ℂ) :
    (1 - G.rwLaplacian) * X = G.complexRandomWalkStep X := by
  simp [rwLaplacian, complexRandomWalkStep]

/-! ### 4. Path Phases and Structural Balance -/

/-- Sum of edge phases along a walk in `G.supportGraph` prior to modulo `2π` reduction. -/
noncomputable def walkRawPhase (G : ComplexWeightedGraph V) :
    ∀ {u v : V}, G.supportGraph.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => edgePhase (G.W u v) + walkRawPhase G p

@[simp]
lemma walkRawPhase_nil (G : ComplexWeightedGraph V) (u : V) :
    G.walkRawPhase (.nil : G.supportGraph.Walk u u) = 0 := by
  unfold walkRawPhase; rfl

@[simp]
lemma walkRawPhase_cons (G : ComplexWeightedGraph V) {u v w : V}
    (h : G.supportGraph.Adj u v) (p : G.supportGraph.Walk v w) :
    G.walkRawPhase (.cons h p) = edgePhase (G.W u v) + G.walkRawPhase p := by
  cases p <;> rfl

lemma walkRawPhase_append (G : ComplexWeightedGraph V) {u v w : V}
    (p : G.supportGraph.Walk u v) (q : G.supportGraph.Walk v w) :
    G.walkRawPhase (p.append q) = G.walkRawPhase p + G.walkRawPhase q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Path phase `θ(P) := (∑_{e ∈ P} θ(e)) mod 2π ∈ [0, 2π)`. -/
noncomputable def walkPhase (G : ComplexWeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) : ℝ :=
  G.walkRawPhase p - 2 * Real.pi * ⌊G.walkRawPhase p / (2 * Real.pi)⌋

lemma walkPhase_def (G : ComplexWeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) :
    G.walkPhase p = G.walkRawPhase p - 2 * Real.pi * ⌊G.walkRawPhase p / (2 * Real.pi)⌋ := by
  unfold walkPhase; rfl

lemma walkPhase_nonneg (G : ComplexWeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) :
    0 ≤ G.walkPhase p := by
  unfold walkPhase
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hle : (⌊G.walkRawPhase p / (2 * Real.pi)⌋ : ℝ) ≤ G.walkRawPhase p / (2 * Real.pi) :=
    Int.floor_le _
  have hmul : (⌊G.walkRawPhase p / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ G.walkRawPhase p :=
    (le_div_iff₀ h2pi).mp hle
  linarith

lemma walkPhase_lt_two_pi (G : ComplexWeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) :
    G.walkPhase p < 2 * Real.pi := by
  unfold walkPhase
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hlt : G.walkRawPhase p / (2 * Real.pi) < (⌊G.walkRawPhase p / (2 * Real.pi)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hmul : G.walkRawPhase p < ((⌊G.walkRawPhase p / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp hlt
  linarith

lemma walkPhase_eq_zero_iff_exp_eq_one (G : ComplexWeightedGraph V) {u v : V}
    (p : G.supportGraph.Walk u v) :
    G.walkPhase p = 0 ↔ Complex.exp (Complex.I * (G.walkRawPhase p : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · intro h0
    set k := ⌊G.walkRawPhase p / (2 * Real.pi)⌋
    refine ⟨k, ?_⟩
    have hraw : G.walkRawPhase p = (k : ℝ) * (2 * Real.pi) := by
      unfold walkPhase at h0
      linarith
    rw [hraw, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · rintro ⟨k, hk⟩
    have h2piC : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    have him := congrArg Complex.im hk
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, h2piC] at him
    have hdiv : G.walkRawPhase p / (2 * Real.pi) = (k : ℝ) := by
      rw [div_eq_iff h2pi]
      linarith
    unfold walkPhase
    rw [hdiv, Int.floor_intCast]
    linarith

/-- A complex-weighted graph is structurally balanced if every closed walk (including any nonzero
self-loop) has phase `0` mod `2π`. -/
@[expose] def IsStructurallyBalanced (G : ComplexWeightedGraph V) : Prop :=
  (∀ v : V, G.W v v ≠ 0 → edgePhase (G.W v v) = 0) ∧
    ∀ (v : V) (c : G.supportGraph.Walk v v), G.walkPhase c = 0

lemma isStructurallyBalanced_iff (G : ComplexWeightedGraph V) :
    G.IsStructurallyBalanced ↔
      (∀ v : V, G.W v v ≠ 0 → edgePhase (G.W v v) = 0) ∧
        ∀ (v : V) (c : G.supportGraph.Walk v v), G.walkPhase c = 0 :=
  Iff.rfl

/-- Partition conditions `(i)`–`(iii)` characterizing structural balance via intra-cluster,
inter-cluster, and quotient-cycle phase constraints. -/
@[expose] def IsBalancedPartition (G : ComplexWeightedGraph V) {l_p : ℕ} (σ : V → Fin l_p) : Prop :=
  Function.Surjective σ ∧
    (∀ u v : V, G.W u v ≠ 0 → σ u = σ v → edgePhase (G.W u v) = 0) ∧
    (∃ θ : Fin l_p → Fin l_p → ℝ,
      (∀ a : Fin l_p, θ a a = 0) ∧
      (∀ a b : Fin l_p, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1) ∧
      (∀ u v : V, G.W u v ≠ 0 → edgePhase (G.W u v) = θ (σ u) (σ v)) ∧
      ∀ (a : Fin l_p) (c : (⊤ : SimpleGraph (Fin l_p)).Walk a a),
        Complex.exp (Complex.I * ((c.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) = 1)

lemma isBalancedPartition_iff (G : ComplexWeightedGraph V) {l_p : ℕ} (σ : V → Fin l_p) :
    G.IsBalancedPartition σ ↔
      Function.Surjective σ ∧
        (∀ u v : V, G.W u v ≠ 0 → σ u = σ v → edgePhase (G.W u v) = 0) ∧
        (∃ θ : Fin l_p → Fin l_p → ℝ,
          (∀ a : Fin l_p, θ a a = 0) ∧
          (∀ a b : Fin l_p, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1) ∧
          (∀ u v : V, G.W u v ≠ 0 → edgePhase (G.W u v) = θ (σ u) (σ v)) ∧
          ∀ (a : Fin l_p) (c : (⊤ : SimpleGraph (Fin l_p)).Walk a a),
            Complex.exp (Complex.I * ((c.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) = 1) :=
  Iff.rfl

/-! ### 5. CWCN Layer Operators and Edge-Weight Predictors -/

/-- Continuous-time CWCN evolution `-σ((I - P)(I_n ⊗ M₁) X(t) M₂)`. -/
noncomputable def cwcnDiffusionODE (G : ComplexWeightedGraph V) {f : ℕ}
    (σ : Matrix V (Fin f) ℂ → Matrix V (Fin f) ℂ)
    (M₁ : ℂ) (M₂ : Matrix (Fin f) (Fin f) ℂ)
    (X : Matrix V (Fin f) ℂ) : Matrix V (Fin f) ℂ :=
  -σ (G.rwLaplacian * (M₁ • X * M₂))

lemma cwcnDiffusionODE_def (G : ComplexWeightedGraph V) {f : ℕ}
    (σ : Matrix V (Fin f) ℂ → Matrix V (Fin f) ℂ)
    (M₁ : ℂ) (M₂ : Matrix (Fin f) (Fin f) ℂ)
    (X : Matrix V (Fin f) ℂ) :
    G.cwcnDiffusionODE σ M₁ M₂ X = -σ (G.rwLaplacian * (M₁ • X * M₂)) := by
  unfold cwcnDiffusionODE; rfl

/-- Discrete-time CWCN layer update `X(l+1) = X(l) - σ((I - P)(I_n ⊗ M₁^l) X(l) M₂^l)`. -/
noncomputable def cwcnLayerStep (G : ComplexWeightedGraph V) {f : ℕ}
    (σ : Matrix V (Fin f) ℂ → Matrix V (Fin f) ℂ)
    (M₁ : ℂ) (M₂ : Matrix (Fin f) (Fin f) ℂ)
    (X : Matrix V (Fin f) ℂ) : Matrix V (Fin f) ℂ :=
  X - σ (G.rwLaplacian * (M₁ • X * M₂))

lemma cwcnLayerStep_def (G : ComplexWeightedGraph V) {f : ℕ}
    (σ : Matrix V (Fin f) ℂ → Matrix V (Fin f) ℂ)
    (M₁ : ℂ) (M₂ : Matrix (Fin f) (Fin f) ℂ)
    (X : Matrix V (Fin f) ℂ) :
    G.cwcnLayerStep σ M₁ M₂ X = X - σ (G.rwLaplacian * (M₁ • X * M₂)) := by
  unfold cwcnLayerStep; rfl

end ComplexWeightedGraph

/-- View a complex feature matrix `X ∈ ℂ^{V × f}` as real node feature vectors in `ℝ^{2f}`. -/
@[expose] def complexToRealFeature {V : Type*} {f : ℕ} (X : Matrix V (Fin f) ℂ) (i : V) :
    Fin (2 * f) → ℝ :=
  fun r ↦
    if h : r.val < f then
      (X i ⟨r.val, h⟩).re
    else
      (X i ⟨r.val - f, by omega⟩).im

lemma complexToRealFeature_def {V : Type*} {f : ℕ} (X : Matrix V (Fin f) ℂ) (i : V) :
    complexToRealFeature X i =
      fun r ↦
        if h : r.val < f then
          (X i ⟨r.val, h⟩).re
        else
          (X i ⟨r.val - f, by omega⟩).im := rfl

@[simp]
lemma complexToRealFeature_apply {V : Type*} {f : ℕ} (X : Matrix V (Fin f) ℂ) (i : V)
    (r : Fin (2 * f)) :
    complexToRealFeature X i r =
      if h : r.val < f then
        (X i ⟨r.val, h⟩).re
      else
        (X i ⟨r.val - f, by omega⟩).im := rfl

/-- Concatenate two real node feature vectors `x_i, x_j ∈ ℝ^k` into `[x_i || x_j] ∈ ℝ^{2k}`. -/
@[expose] def concatFeature {k : ℕ} (x y : Fin k → ℝ) : Fin (2 * k) → ℝ :=
  fun r ↦
    if h : r.val < k then
      x ⟨r.val, h⟩
    else
      y ⟨r.val - k, by omega⟩

lemma concatFeature_def {k : ℕ} (x y : Fin k → ℝ) :
    concatFeature x y =
      fun r ↦
        if h : r.val < k then
          x ⟨r.val, h⟩
        else
          y ⟨r.val - k, by omega⟩ := rfl

@[simp]
lemma concatFeature_apply {k : ℕ} (x y : Fin k → ℝ) (r : Fin (2 * k)) :
    concatFeature x y r =
      if h : r.val < k then
        x ⟨r.val, h⟩
      else
        y ⟨r.val - k, by omega⟩ := rfl

/-- Identify `(a, b) ∈ ℝ²` with `a + i b ∈ ℂ`. -/
@[expose] def realPairToComplex (y : Fin 2 → ℝ) : ℂ :=
  ⟨y 0, y 1⟩

@[simp]
lemma realPairToComplex_re (y : Fin 2 → ℝ) : (realPairToComplex y).re = y 0 := by
  unfold realPairToComplex; rfl

@[simp]
lemma realPairToComplex_im (y : Fin 2 → ℝ) : (realPairToComplex y).im = y 1 := by
  unfold realPairToComplex; rfl

/-- Hermitian edge-weight predictor `Φ`: uses `[x_i || x_j]` for `i ≤ j` and the conjugate of
the `(j, i)` evaluation for `i > j`, guaranteeing `Φ(i, j) = Φ(j, i)*` for arbitrary MLP
parameters when `H` is symmetric. -/
@[expose] noncomputable def edgeWeightPredictor {n f : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2)
    (act : ℝ → ℝ) (X : Matrix (Fin n) (Fin f) ℂ) (i j : Fin n) : ℂ :=
  if H.Adj i j then
    if i ≤ j then
      realPairToComplex
        (Φ_mlp.realizeAt act hin hout
          (concatFeature (complexToRealFeature X i) (complexToRealFeature X j)))
    else
      starRingEnd ℂ
        (realPairToComplex
          (Φ_mlp.realizeAt act hin hout
            (concatFeature (complexToRealFeature X j) (complexToRealFeature X i))))
  else
    0

lemma edgeWeightPredictor_def {n f : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2)
    (act : ℝ → ℝ) (X : Matrix (Fin n) (Fin f) ℂ) (i j : Fin n) :
    edgeWeightPredictor H Φ_mlp hin hout act X i j =
      if H.Adj i j then
        if i ≤ j then
          realPairToComplex
            (Φ_mlp.realizeAt act hin hout
              (concatFeature (complexToRealFeature X i) (complexToRealFeature X j)))
        else
          starRingEnd ℂ
            (realPairToComplex
              (Φ_mlp.realizeAt act hin hout
                (concatFeature (complexToRealFeature X j) (complexToRealFeature X i))))
      else
        0 := rfl

/-- Unsymmetrized edge-weight predictor using `[x_i || x_j]` in both the `i ≤ j` and `i > j`
branches. -/
@[expose] noncomputable def edgeWeightPredictorRaw {n f : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2)
    (act : ℝ → ℝ) (X : Matrix (Fin n) (Fin f) ℂ) (i j : Fin n) : ℂ :=
  if H.Adj i j then
    if i ≤ j then
      realPairToComplex
        (Φ_mlp.realizeAt act hin hout
          (concatFeature (complexToRealFeature X i) (complexToRealFeature X j)))
    else
      starRingEnd ℂ
        (realPairToComplex
          (Φ_mlp.realizeAt act hin hout
            (concatFeature (complexToRealFeature X i) (complexToRealFeature X j))))
  else
    0

lemma edgeWeightPredictorRaw_def {n f : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2)
    (act : ℝ → ℝ) (X : Matrix (Fin n) (Fin f) ℂ) (i j : Fin n) :
    edgeWeightPredictorRaw H Φ_mlp hin hout act X i j =
      if H.Adj i j then
        if i ≤ j then
          realPairToComplex
            (Φ_mlp.realizeAt act hin hout
              (concatFeature (complexToRealFeature X i) (complexToRealFeature X j)))
        else
          starRingEnd ℂ
            (realPairToComplex
              (Φ_mlp.realizeAt act hin hout
                (concatFeature (complexToRealFeature X i) (complexToRealFeature X j))))
      else
        0 := rfl

lemma edgeWeightPredictor_hermitian {n f : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2)
    (act : ℝ → ℝ) (X : Matrix (Fin n) (Fin f) ℂ) :
    (Matrix.of fun i j ↦ edgeWeightPredictor H Φ_mlp hin hout act X i j).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, edgeWeightPredictor]
  by_cases hadj : H.Adj j i
  · have hadj' : H.Adj i j := hadj.symm
    simp only [hadj, hadj', ↓reduceIte]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle : i ≤ j := hij.le
      have hnotle : ¬ j ≤ i := not_le.mpr hij
      simp [hle, hnotle]
    · exact absurd hadj (H.loopless.irrefl i)
    · have hnotle : ¬ i ≤ j := not_le.mpr hji
      have hle : j ≤ i := hji.le
      simp [hnotle, hle]
  · have hadj' : ¬ H.Adj i j := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- Non-degenerate 3-node Hermitian complex-weighted triangle (`W_{01} = i`, `W_{12} = i`,
`W_{20} = -1`, `W_{10} = -i`, `W_{21} = -i`, `W_{02} = -1`) witnessing `ComplexWeightedGraph`
with non-real complex entries and cycle phase `π/2 + π/2 + π = 2π ≡ 0 (mod 2π)`. -/
noncomputable def triangleBalancedExample : ComplexWeightedGraph (Fin 3) where
  W := Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 0 then -Complex.I
    else if i = 1 ∧ j = 2 then Complex.I
    else if i = 2 ∧ j = 1 then -Complex.I
    else if i = 2 ∧ j = 0 then (-1 : ℂ)
    else if i = 0 ∧ j = 2 then (-1 : ℂ)
    else 0
  isHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma triangleBalancedExample_apply (i j : Fin 3) :
    triangleBalancedExample.W i j =
      if i = 0 ∧ j = 1 then Complex.I
      else if i = 1 ∧ j = 0 then -Complex.I
      else if i = 1 ∧ j = 2 then Complex.I
      else if i = 2 ∧ j = 1 then -Complex.I
      else if i = 2 ∧ j = 0 then (-1 : ℂ)
      else if i = 0 ∧ j = 2 then (-1 : ℂ)
      else 0 := by
  unfold triangleBalancedExample
  rfl

end Papers.arxiv_2511_13937
