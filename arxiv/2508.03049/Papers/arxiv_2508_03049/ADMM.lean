module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhang, Chao Yi, Mingxi Ma, Mengling He,
   Chao Wang, "Low-rankness and Smoothness Meet Subspace: A Unified Tensor Regularization for
   Hyperspectral Image Super-resolution", arXiv:2508.03049, https://arxiv.org/abs/2508.03049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.CircularSVD
public import Papers.arxiv_2508_03049.Model
public import TauCeti.Analysis.InnerProductSpace.Sylvester

/-!
# ADMM Solver & Closed-Form Subproblems (`arXiv:2508.03049`, Section 3.4 & Algorithm 1)

Formalizes the variable splitting, augmented Lagrangian, and seven-subproblem ADMM scheme from
Section 3.4 (Eqs. (18)–(30)) and Algorithm 1 of Zhang et al., `arXiv:2508.03049`:
- Variable splitting constraints `G_t = C` and `H_t^n = ∇_t(G_t^n)` (Eq. (18)) and augmented
  Lagrangian `L(C, H_1..3, G_1..3; V_1..3, M_1..3)` (Eq. (19));
- `C_{(3)}`-subproblem (Eq. (21)): strong convexity with modulus `3 μ`, equivalence with the
  Sylvester equation `Q_1 C_{(3)} + C_{(3)} Q_2 = Q_3^{k+1}` (Eqs. (22)–(23)), and existence and
  uniqueness of the solution;
- `H_t`-subproblem (Eqs. (24)–(27)): cluster-separable LTNN proximal optimization and closed-form
  stationary thresholding operator `S_{LTNN}^{α_t/(2μ), ε}`;
- `G_t`-subproblem (Eqs. (28)–(30)): discrete Helmholtz linear system
  `(I + ∇_t^T ∇_t)(G_t) = C^{k+1} - M_t^k/(2μ) + ∇_t^T(H_t^{k+1} + V_t^k/(2μ))`, exact quadratic
  variational optimality, and cluster-adjoint normal equation;
- Dual multiplier updates `V_t^{k+1}` and `M_t^{k+1}` and full ADMM iteration relation (Eq. (20),
  Algorithm 1).
-/

@[expose] public section

namespace Papers.arxiv_2508_03049

open scoped Matrix
open TubalTensor

section SplittingAndAugmentedLagrangian

variable {W H S w h s L N q : ℕ}

private lemma frobNorm_smul_real {I₁ I₂ I₃ : ℕ} (c : ℝ) (X : Tensor3 ℝ I₁ I₂ I₃) :
    frobNorm (c • X) = |c| * frobNorm X := by
  have hsq : frobNorm (c • X) ^ 2 = (|c| * frobNorm X) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq, RCLike.re_to_real, RCLike.re_to_real,
      frobInner_def, frobInner_def]
    simp only [star_trivial, Pi.smul_apply, smul_eq_mul, sq_abs]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg c) (frobNorm_nonneg X))).1 hsq

/-- Primal-dual iterate state `(C, G_1..3, H_1..3, M_1..3, V_1..3)` of Algorithm 1
(`arXiv:2508.03049`, Eqs. (18)–(20)). -/
structure ADMMState (W H L : ℕ) (G : PatchClustering W H L N q) where
  /-- Subspace coefficient tensor `C ∈ ℝ^{W × H × L}`. -/
  C : Tensor3 ℝ W H L
  /-- Auxiliary spatial-spectral coefficient copies `G_t ∈ ℝ^{W × H × L}` for `t ∈ {0, 1, 2}`. -/
  G_var : Fin 3 → Tensor3 ℝ W H L
  /-- Auxiliary cluster-grouped gradient tensors `H_t^n ∈ ℝ^{K_n × L × q}`. -/
  H_var : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q
  /-- Dual multipliers `M_t ∈ ℝ^{W × H × L}` for `G_t = C`. -/
  M_dual : Fin 3 → Tensor3 ℝ W H L
  /-- Dual multipliers `V_t^n ∈ ℝ^{K_n × L × q}` for `H_t^n = ∇_t(G_t^n)`. -/
  V_dual : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q

/-- Linear feasibility constraints `G_t = C` and `H_t^n = ∇_t(G_t^n)` of the split problem
(`arXiv:2508.03049`, Eq. (18)). -/
def IsSplittingFeasible (G : PatchClustering W H L N q) (st : ADMMState W H L G) : Prop :=
  (∀ t : Fin 3, st.G_var t = st.C) ∧
    (∀ (t : Fin 3) (n : Fin N), st.H_var t n = modeGrad t (extractGroupTensor G (st.G_var t) n))

/-- Augmented Lagrangian function `L(C, H_1..3, G_1..3; V_1..3, M_1..3)` with penalty parameter
`μ > 0` (`arXiv:2508.03049`, Eq. (19)). -/
noncomputable def augmentedLagrangian (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε μ : ℝ)
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (st : ADMMState W H L G) : ℝ :=
  jlrstFidelity M R X Y st.C +
    μ * ∑ t : Fin 3, frobNorm (st.G_var t - st.C + ((2 * μ)⁻¹) • st.M_dual t) ^ 2 +
    μ * ∑ t : Fin 3, ∑ n : Fin N,
      frobNorm (st.H_var t n - modeGrad t (extractGroupTensor G (st.G_var t) n) +
        ((2 * μ)⁻¹) • st.V_dual t n) ^ 2 +
    ∑ t : Fin 3, α t * ∑ n : Fin N, ltnnNorm ε (st.H_var t n)

/-- On the feasible manifold `IsSplittingFeasible G st` (for `μ ≠ 0`), the augmented Lagrangian
reduces to the JLRST objective (Eq. (17)) plus the scaled dual norm squared. -/
theorem augmentedLagrangian_eq_jlrstObjective_of_feasible
    (M : HSISRObservationModel W H S w h s) (R : Matrix (Fin S) (Fin L) ℝ)
    (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε μ : ℝ) (hμ : μ ≠ 0)
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (st : ADMMState W H L G)
    (hfeas : IsSplittingFeasible G st) :
    augmentedLagrangian M R G α ε μ X Y st =
      jlrstObjective M R G α ε X Y st.C +
        (4 * μ)⁻¹ * (∑ t : Fin 3, frobNorm (st.M_dual t) ^ 2 +
          ∑ t : Fin 3, ∑ n : Fin N, frobNorm (st.V_dual t n) ^ 2) := by
  rcases hfeas with ⟨hGC, hHG⟩
  have hM_term :
      μ * ∑ t : Fin 3, frobNorm (st.G_var t - st.C + ((2 * μ)⁻¹) • st.M_dual t) ^ 2 =
        (4 * μ)⁻¹ * ∑ t : Fin 3, frobNorm (st.M_dual t) ^ 2 := by
    have h1 :
        ∑ t : Fin 3, frobNorm (st.G_var t - st.C + ((2 * μ)⁻¹) • st.M_dual t) ^ 2 =
          ((2 * μ)⁻¹) ^ 2 * ∑ t : Fin 3, frobNorm (st.M_dual t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hGC t, sub_self, zero_add, frobNorm_smul_real, mul_pow, sq_abs]
    rw [h1, ← mul_assoc]
    congr 1
    field_simp [hμ]
    ring
  have hV_term :
      μ * ∑ t : Fin 3, ∑ n : Fin N,
        frobNorm (st.H_var t n - modeGrad t (extractGroupTensor G (st.G_var t) n) +
          ((2 * μ)⁻¹) • st.V_dual t n) ^ 2 =
        (4 * μ)⁻¹ * ∑ t : Fin 3, ∑ n : Fin N, frobNorm (st.V_dual t n) ^ 2 := by
    have h1 :
        ∑ t : Fin 3, ∑ n : Fin N,
          frobNorm (st.H_var t n - modeGrad t (extractGroupTensor G (st.G_var t) n) +
            ((2 * μ)⁻¹) • st.V_dual t n) ^ 2 =
          ((2 * μ)⁻¹) ^ 2 * ∑ t : Fin 3, ∑ n : Fin N, frobNorm (st.V_dual t n) ^ 2 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hHG t n, sub_self, zero_add, frobNorm_smul_real, mul_pow, sq_abs]
    rw [h1, ← mul_assoc]
    congr 1
    field_simp [hμ]
    ring
  have hreg :
      ∑ t : Fin 3, α t * ∑ n : Fin N, ltnnNorm ε (st.H_var t n) =
        jlrstRegularizer G α ε st.C := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hHG t n, hGC t]
  rw [augmentedLagrangian, jlrstObjective_def, hM_term, hV_term, hreg]
  ring

end SplittingAndAugmentedLagrangian

section CSubproblemAndSylvester

variable {W H S w h s L : ℕ}

/-- Matrix Frobenius inner product `⟨A, B⟩_F = ∑ i, ∑ j, A i j * B i j`. -/
def matFrobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j * B i j

theorem matFrobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := rfl

private lemma matFrobInner_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ matFrobInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma frobNorm_mode3Fold_sq {I₁ I₂ I₃ : ℕ} (A : Matrix (Fin I₃) (Fin I₁ × Fin I₂) ℝ) :
    frobNorm (mode3Fold A) ^ 2 = matFrobInner A A := by
  rw [frobNorm_sq, frobInner_def, RCLike.re_to_real]
  simp only [star_trivial, mode3Fold_apply, matFrobInner, Fintype.sum_prod_type]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma frobNorm_sq_eq_matFrobInner_mode3Unfold {I₁ I₂ I₃ : ℕ} (Z : Tensor3 ℝ I₁ I₂ I₃) :
    frobNorm Z ^ 2 = matFrobInner (mode3Unfold Z) (mode3Unfold Z) := by
  rw [← mode3Fold_mode3Unfold Z, frobNorm_mode3Fold_sq, mode3Fold_mode3Unfold]

/-- Objective function of the `C_{(3)}`-subproblem (`arXiv:2508.03049`, Eq. (21)):
`Φ_C(C) = ‖X_{(3)} - R C_{(3)} B S‖_F^2 + ‖Y_{(3)} - F R C_{(3)}‖_F^2 +
μ ∑_{t=1}^3 ‖G_t - C + M_t/(2μ)‖_F^2`. -/
noncomputable def cSubproblemObj (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) (C : Tensor3 ℝ W H L) : ℝ :=
  jlrstFidelity M R X Y C +
    μ * ∑ t : Fin 3, frobNorm (G_var t - C + ((2 * μ)⁻¹) • M_dual t) ^ 2

/-- Left Sylvester coefficient matrix `Q_1 = (F R)^T (F R) + 3 μ I_L` (`arXiv:2508.03049`,
Eq. (23)). -/
def sylvesterQ1 (M : HSISRObservationModel W H S w h s) (R : Matrix (Fin S) (Fin L) ℝ)
    (μ : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (M.F * R)ᵀ * (M.F * R) + (3 * μ) • (1 : Matrix (Fin L) (Fin L) ℝ)

theorem sylvesterQ1_def (M : HSISRObservationModel W H S w h s) (R : Matrix (Fin S) (Fin L) ℝ)
    (μ : ℝ) :
    sylvesterQ1 M R μ = (M.F * R)ᵀ * (M.F * R) + (3 * μ) • (1 : Matrix (Fin L) (Fin L) ℝ) := rfl

/-- Right Sylvester coefficient matrix `Q_2 = (B S)(B S)^T` (`arXiv:2508.03049`, Eq. (23)). -/
def sylvesterQ2 (M : HSISRObservationModel W H S w h s) :
    Matrix (Fin W × Fin H) (Fin W × Fin H) ℝ :=
  (M.B * M.S_down) * (M.B * M.S_down)ᵀ

theorem sylvesterQ2_def (M : HSISRObservationModel W H S w h s) :
    sylvesterQ2 M = (M.B * M.S_down) * (M.B * M.S_down)ᵀ := rfl

/-- Right-hand side matrix `Q_3^{k+1}` of the Sylvester equation (`arXiv:2508.03049`,
Eq. (23)):
`Q_3 = (F R)^T Y_{(3)} + R^T X_{(3)} (B S)^T + μ ∑_{t=1}^3 (G_{t(3)} + M_{t(3)}/(2μ))`. -/
noncomputable def sylvesterQ3 (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) : Matrix (Fin L) (Fin W × Fin H) ℝ :=
  (M.F * R)ᵀ * mode3Unfold Y + Rᵀ * mode3Unfold X * (M.B * M.S_down)ᵀ +
    μ • ∑ t : Fin 3, (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t))

theorem sylvesterQ3_def (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) :
    sylvesterQ3 M R μ X Y G_var M_dual =
      (M.F * R)ᵀ * mode3Unfold Y + Rᵀ * mode3Unfold X * (M.B * M.S_down)ᵀ +
        μ • ∑ t : Fin 3, (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t)) := rfl

/-- Sylvester matrix equation `Q_1 C_{(3)} + C_{(3)} Q_2 = Q_3` (`arXiv:2508.03049`,
Eq. (22)). -/
def IsSylvesterStationaryC (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) (C : Tensor3 ℝ W H L) : Prop :=
  sylvesterQ1 M R μ * mode3Unfold C + mode3Unfold C * sylvesterQ2 M =
    sylvesterQ3 M R μ X Y G_var M_dual

theorem IsSylvesterStationaryC_def (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) (C : Tensor3 ℝ W H L) :
    IsSylvesterStationaryC M R μ X Y G_var M_dual C ↔
      sylvesterQ1 M R μ * mode3Unfold C + mode3Unfold C * sylvesterQ2 M =
        sylvesterQ3 M R μ X Y G_var M_dual := Iff.rfl

private lemma matFrobInner_mul_left {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix m p ℝ) :
    matFrobInner (A * B) C = matFrobInner B (Aᵀ * C) := by
  simp only [matFrobInner, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma matFrobInner_mul_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix m p ℝ) :
    matFrobInner (A * B) C = matFrobInner A (C * Bᵀ) := by
  simp only [matFrobInner, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma matFrobInner_sub_self {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    matFrobInner (A - B) (A - B) =
      matFrobInner A A - 2 * matFrobInner A B + matFrobInner B B := by
  simp only [matFrobInner, Matrix.sub_apply]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma matFrobInner_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) :
    matFrobInner (A + B) C = matFrobInner A C + matFrobInner B C := by
  simp only [matFrobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma matFrobInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    matFrobInner (c • A) B = c * matFrobInner A B := by
  simp only [matFrobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma matFrobInner_zero_left {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    matFrobInner (0 : Matrix m n ℝ) B = 0 := by
  simp [matFrobInner]

/-- **Strong convexity and exact optimality of the Sylvester update** (`arXiv:2508.03049`,
Eqs. (21)–(23)): when `Rᵀ R = I_L`, if `C_*` satisfies
`Q_1 C_{*(3)} + C_{*(3)} Q_2 = Q_3`, then for every `C : Tensor3 ℝ W H L`,
`Φ_C(C) - Φ_C(C_*) ≥ 3 μ ‖C - C_*‖_F^2`. -/
theorem cSubproblem_strong_convexity (M : HSISRObservationModel W H S w h s)
    {R : Matrix (Fin S) (Fin L) ℝ} (hR : R.IsOrthonormalCols)
    {μ : ℝ} (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) (C_opt C : Tensor3 ℝ W H L)
    (hstat : IsSylvesterStationaryC M R μ X Y G_var M_dual C_opt) :
    cSubproblemObj M R μ X Y G_var M_dual C - cSubproblemObj M R μ X Y G_var M_dual C_opt ≥
      3 * μ * frobNorm (C - C_opt) ^ 2 := by
  set D : Matrix (Fin L) (Fin W × Fin H) ℝ := mode3Unfold C - mode3Unfold C_opt
  set A₁ : Matrix (Fin S) (Fin w × Fin h) ℝ :=
    mode3Unfold X - R * mode3Unfold C_opt * M.B * M.S_down
  set B₁ : Matrix (Fin S) (Fin w × Fin h) ℝ := R * D * M.B * M.S_down
  set A₂ : Matrix (Fin s) (Fin W × Fin H) ℝ :=
    mode3Unfold Y - M.F * R * mode3Unfold C_opt
  set B₂ : Matrix (Fin s) (Fin W × Fin H) ℝ := M.F * R * D
  have hX_split : mode3Unfold X - R * mode3Unfold C * M.B * M.S_down = A₁ - B₁ := by
    have hC : mode3Unfold C = mode3Unfold C_opt + D := by dsimp [D]; abel
    rw [hC]; simp only [A₁, B₁, Matrix.mul_add, Matrix.add_mul]; abel
  have hY_split : mode3Unfold Y - M.F * R * mode3Unfold C = A₂ - B₂ := by
    have hC : mode3Unfold C = mode3Unfold C_opt + D := by dsimp [D]; abel
    rw [hC]; simp only [A₂, B₂, Matrix.mul_add]; abel
  have hterm1 :
      frobNorm (mode3Fold (mode3Unfold X - R * mode3Unfold C * M.B * M.S_down)) ^ 2 =
        frobNorm (mode3Fold A₁) ^ 2 - 2 * matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ) D +
          matFrobInner B₁ B₁ := by
    rw [hX_split, frobNorm_mode3Fold_sq, frobNorm_mode3Fold_sq, matFrobInner_sub_self]
    have hcross : matFrobInner A₁ B₁ = matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ) D := by
      have hcomm : matFrobInner A₁ B₁ = matFrobInner B₁ A₁ := by
        simp only [matFrobInner]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      have hB₁ : B₁ = R * (D * (M.B * M.S_down)) := by simp only [B₁, Matrix.mul_assoc]
      rw [hB₁, matFrobInner_mul_left, matFrobInner_mul_right, Matrix.mul_assoc]
      simp only [matFrobInner]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcross]
  have hterm2 :
      frobNorm (mode3Fold (mode3Unfold Y - M.F * R * mode3Unfold C)) ^ 2 =
        frobNorm (mode3Fold A₂) ^ 2 - 2 * matFrobInner ((M.F * R)ᵀ * A₂) D +
          matFrobInner B₂ B₂ := by
    rw [hY_split, frobNorm_mode3Fold_sq, frobNorm_mode3Fold_sq, matFrobInner_sub_self]
    have hcross : matFrobInner A₂ B₂ = matFrobInner ((M.F * R)ᵀ * A₂) D := by
      have hcomm : matFrobInner A₂ B₂ = matFrobInner B₂ A₂ := by
        simp only [matFrobInner]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, show B₂ = (M.F * R) * D from rfl, matFrobInner_mul_left]
      simp only [matFrobInner]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcross]
  have hterm3 :
      μ * ∑ t : Fin 3, frobNorm (G_var t - C + ((2 * μ)⁻¹) • M_dual t) ^ 2 =
        μ * ∑ t : Fin 3, frobNorm (G_var t - C_opt + ((2 * μ)⁻¹) • M_dual t) ^ 2 -
          2 * μ * ∑ t : Fin 3,
            matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
              mode3Unfold C_opt) D +
          3 * μ * matFrobInner D D := by
    have hsum :
        ∑ t : Fin 3, frobNorm (G_var t - C + ((2 * μ)⁻¹) • M_dual t) ^ 2 =
          ∑ t : Fin 3, frobNorm (G_var t - C_opt + ((2 * μ)⁻¹) • M_dual t) ^ 2 -
            2 * ∑ t : Fin 3,
              matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
                mode3Unfold C_opt) D +
            3 * matFrobInner D D := by
      have hterm_t : ∀ t : Fin 3,
          frobNorm (G_var t - C + ((2 * μ)⁻¹) • M_dual t) ^ 2 =
            frobNorm (G_var t - C_opt + ((2 * μ)⁻¹) • M_dual t) ^ 2 -
              2 * matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
                mode3Unfold C_opt) D +
              matFrobInner D D := fun t ↦ by
        rw [frobNorm_sq_eq_matFrobInner_mode3Unfold, frobNorm_sq_eq_matFrobInner_mode3Unfold]
        set E_t : Matrix (Fin L) (Fin W × Fin H) ℝ :=
          mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) - mode3Unfold C_opt
        have hunf :
            mode3Unfold (G_var t - C + ((2 * μ)⁻¹) • M_dual t) = E_t - D := by
          ext k p
          simp only [E_t, D, mode3Unfold_apply, Pi.add_apply, Pi.sub_apply,
            Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hunf0 :
            mode3Unfold (G_var t - C_opt + ((2 * μ)⁻¹) • M_dual t) = E_t := by
          ext k p
          simp only [E_t, mode3Unfold_apply, Pi.add_apply, Pi.sub_apply,
            Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hunf, hunf0, matFrobInner_sub_self]
      simp only [hterm_t, Fin.sum_univ_three]
      ring
    rw [hsum]
    ring
  have hRTR : Rᵀ * R = 1 := (Matrix.isOrthonormalCols_iff).1 hR
  have hsub_eq :
      Rᵀ * A₁ * (M.B * M.S_down)ᵀ + (M.F * R)ᵀ * A₂ +
        μ • ∑ t : Fin 3,
          (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
            mode3Unfold C_opt) =
      sylvesterQ3 M R μ X Y G_var M_dual -
        (sylvesterQ1 M R μ * mode3Unfold C_opt + mode3Unfold C_opt * sylvesterQ2 M) := by
    have hA₁ :
        Rᵀ * A₁ * (M.B * M.S_down)ᵀ =
          Rᵀ * mode3Unfold X * (M.B * M.S_down)ᵀ - mode3Unfold C_opt * sylvesterQ2 M := by
      have hexp :
          Rᵀ * (mode3Unfold X - R * mode3Unfold C_opt * M.B * M.S_down) * (M.B * M.S_down)ᵀ =
            Rᵀ * mode3Unfold X * (M.B * M.S_down)ᵀ -
              (Rᵀ * R) * mode3Unfold C_opt * ((M.B * M.S_down) * (M.B * M.S_down)ᵀ) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [show A₁ = mode3Unfold X - R * mode3Unfold C_opt * M.B * M.S_down from rfl, hexp,
        hRTR, Matrix.one_mul, sylvesterQ2]
    have hA₂ :
        (M.F * R)ᵀ * A₂ =
          (M.F * R)ᵀ * mode3Unfold Y - ((M.F * R)ᵀ * (M.F * R)) * mode3Unfold C_opt := by
      simp only [A₂, Matrix.mul_sub, Matrix.mul_assoc]
    have hA₃ :
        μ • ∑ t : Fin 3,
          (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
            mode3Unfold C_opt) =
          μ • ∑ t : Fin 3, (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t)) -
            ((3 * μ) • (1 : Matrix (Fin L) (Fin L) ℝ)) * mode3Unfold C_opt := by
      simp only [Fin.sum_univ_three, smul_add, smul_sub, Matrix.smul_mul, Matrix.one_mul]
      ext k p
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hA₁, hA₂, hA₃, sylvesterQ1, sylvesterQ3, Matrix.add_mul]
    abel
  have hgrad_zero :
      Rᵀ * A₁ * (M.B * M.S_down)ᵀ + (M.F * R)ᵀ * A₂ +
        μ • ∑ t : Fin 3,
          (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
            mode3Unfold C_opt) = 0 := by
    rw [hsub_eq, hstat, sub_self]
  have hcross_zero :
      matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ) D + matFrobInner ((M.F * R)ᵀ * A₂) D +
        μ * ∑ t : Fin 3,
          matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
            mode3Unfold C_opt) D = 0 := by
    have hsum_mat :
        matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ + (M.F * R)ᵀ * A₂ +
          μ • ∑ t : Fin 3,
            (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
              mode3Unfold C_opt)) D =
        matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ) D + matFrobInner ((M.F * R)ᵀ * A₂) D +
          μ * ∑ t : Fin 3,
            matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
              mode3Unfold C_opt) D := by
      rw [matFrobInner_add_left, matFrobInner_add_left, matFrobInner_smul_left]
      simp only [Fin.sum_univ_three, matFrobInner_add_left]
    rw [← hsum_mat, hgrad_zero, matFrobInner_zero_left]
  have hD_norm : frobNorm (C - C_opt) ^ 2 = matFrobInner D D := by
    rw [frobNorm_sq_eq_matFrobInner_mode3Unfold]
    rfl
  have hdiff :
      cSubproblemObj M R μ X Y G_var M_dual C - cSubproblemObj M R μ X Y G_var M_dual C_opt =
        matFrobInner B₁ B₁ + matFrobInner B₂ B₂ + 3 * μ * frobNorm (C - C_opt) ^ 2 := by
    simp only [cSubproblemObj, jlrstFidelity_def]
    rw [hterm1, hterm2, hterm3, hD_norm]
    have hlin :
        -2 * matFrobInner (Rᵀ * A₁ * (M.B * M.S_down)ᵀ) D +
          -2 * matFrobInner ((M.F * R)ᵀ * A₂) D -
          2 * μ * ∑ t : Fin 3,
            matFrobInner (mode3Unfold (G_var t) + ((2 * μ)⁻¹) • mode3Unfold (M_dual t) -
              mode3Unfold C_opt) D = 0 := by
      linarith [hcross_zero]
    linarith
  linarith [matFrobInner_nonneg B₁, matFrobInner_nonneg B₂]

/-- Sylvester matrix operator `C ↦ Q_1 C + C Q_2` (`arXiv:2508.03049`, Eq. (22)) as an
`ℝ`-linear endomorphism on `Matrix (Fin L) (Fin W × Fin H) ℝ`. -/
def sylvesterLinearMap (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) :
    Matrix (Fin L) (Fin W × Fin H) ℝ →ₗ[ℝ] Matrix (Fin L) (Fin W × Fin H) ℝ where
  toFun C := sylvesterQ1 M R μ * C + C * sylvesterQ2 M
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c A := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Connection between `sylvesterLinearMap` and `TauCeti`'s `ContinuousLinearMap.sylvester`
on Euclidean spaces: `Q_1 C + C Q_2` corresponds to `(Q_1).sylvester (-Q_2)`. -/
theorem toEuclideanLin_sylvesterLinearMap (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (μ : ℝ) (C : Matrix (Fin L) (Fin W × Fin H) ℝ) :
    Matrix.toEuclideanLin (sylvesterLinearMap M R μ C) =
      ((Matrix.toEuclideanLin (sylvesterQ1 M R μ)).toContinuousLinearMap.sylvester
        (-(Matrix.toEuclideanLin (sylvesterQ2 M)).toContinuousLinearMap)
        (Matrix.toEuclideanLin C).toContinuousLinearMap).toLinearMap := by
  ext x k
  simp only [sylvesterLinearMap, ContinuousLinearMap.sylvester_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.comp_apply,
    neg_apply, PiLp.sub_apply, LinearMap.coe_toContinuousLinearMap']
  change ∑ p : Fin W × Fin H, (sylvesterQ1 M R μ * C + C * sylvesterQ2 M) k p * x.ofLp p =
    (∑ l : Fin L, sylvesterQ1 M R μ k l * ∑ p : Fin W × Fin H, C l p * x.ofLp p) -
      ∑ p : Fin W × Fin H, C k p * -(∑ q : Fin W × Fin H, sylvesterQ2 M p q * x.ofLp q)
  simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  · rw [neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- For `μ > 0`, `sylvesterLinearMap M R μ` is a linear automorphism of
`Matrix (Fin L) (Fin W × Fin H) ℝ`, guaranteeing existence and uniqueness of the Sylvester
subproblem solution (`arXiv:2508.03049`, Eq. (22)). -/
noncomputable def sylvesterLinearEquiv (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Matrix (Fin L) (Fin W × Fin H) ℝ ≃ₗ[ℝ] Matrix (Fin L) (Fin W × Fin H) ℝ :=
  LinearEquiv.ofInjectiveEndo (sylvesterLinearMap M R μ) fun A B hAB ↦ by
    set D : Matrix (Fin L) (Fin W × Fin H) ℝ := A - B
    have hD0 : sylvesterQ1 M R μ * D + D * sylvesterQ2 M = 0 := by
      have hsub : sylvesterLinearMap M R μ D = 0 := by rw [map_sub, hAB, sub_self]
      exact hsub
    have hcoerc :
        matFrobInner D (sylvesterQ1 M R μ * D + D * sylvesterQ2 M) =
          matFrobInner (M.F * R * D) (M.F * R * D) +
            3 * μ * matFrobInner D D +
            matFrobInner (D * (M.B * M.S_down)) (D * (M.B * M.S_down)) := by
      simp only [sylvesterQ1, sylvesterQ2, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      have hcomm : ∀ U V : Matrix (Fin L) (Fin W × Fin H) ℝ,
          matFrobInner U V = matFrobInner V U := fun U V ↦ by
        simp only [matFrobInner]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hadd_r : ∀ U V Z : Matrix (Fin L) (Fin W × Fin H) ℝ,
          matFrobInner U (V + Z) = matFrobInner U V + matFrobInner U Z := fun U V Z ↦ by
        rw [hcomm U (V + Z), matFrobInner_add_left, hcomm V U, hcomm Z U]
      rw [hadd_r, hadd_r]
      have h1 :
          matFrobInner D (((M.F * R)ᵀ * (M.F * R)) * D) =
            matFrobInner (M.F * R * D) (M.F * R * D) := by
        rw [hcomm, Matrix.mul_assoc, matFrobInner_mul_left, Matrix.transpose_transpose]
      have h2 :
          matFrobInner D ((3 * μ) • D) = 3 * μ * matFrobInner D D := by
        rw [hcomm, matFrobInner_smul_left]
      have h3 :
          matFrobInner D (D * ((M.B * M.S_down) * (M.B * M.S_down)ᵀ)) =
            matFrobInner (D * (M.B * M.S_down)) (D * (M.B * M.S_down)) := by
        rw [← Matrix.mul_assoc, hcomm, matFrobInner_mul_right, Matrix.transpose_transpose]
      rw [h1, h2, h3]
    rw [hD0] at hcoerc
    have hzero : matFrobInner D (0 : Matrix (Fin L) (Fin W × Fin H) ℝ) = 0 := by
      simp [matFrobInner]
    rw [hzero] at hcoerc
    have hD_sq0 : matFrobInner D D = 0 := by
      have h1 : 0 ≤ matFrobInner (M.F * R * D) (M.F * R * D) := matFrobInner_nonneg _
      have h2 : 0 ≤ matFrobInner (D * (M.B * M.S_down)) (D * (M.B * M.S_down)) :=
        matFrobInner_nonneg _
      have h3 : 0 ≤ matFrobInner D D := matFrobInner_nonneg _
      nlinarith
    ext k p
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (D i j)).1 hD_sq0 k (Finset.mem_univ k)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (D k j)).1
      hk p (Finset.mem_univ p)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 hp)

/-- Closed-form global minimizer `C^{k+1}` of the `C_{(3)}`-subproblem (`arXiv:2508.03049`,
Eqs. (21)–(23)). -/
noncomputable def cSubproblemUpdate (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) : Tensor3 ℝ W H L :=
  mode3Fold ((sylvesterLinearEquiv M R hμ).symm (sylvesterQ3 M R μ X Y G_var M_dual))

/-- `cSubproblemUpdate` satisfies the Sylvester equation (Eq. (22)) and is the unique global
minimizer of the `C_{(3)}`-subproblem (Eq. (21)). -/
theorem cSubproblemUpdate_is_unique_minimizer (M : HSISRObservationModel W H S w h s)
    {R : Matrix (Fin S) (Fin L) ℝ} (hR : R.IsOrthonormalCols)
    {μ : ℝ} (hμ : 0 < μ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (G_var M_dual : Fin 3 → Tensor3 ℝ W H L) :
    let C_opt := cSubproblemUpdate M R hμ X Y G_var M_dual
    IsSylvesterStationaryC M R μ X Y G_var M_dual C_opt ∧
      ∀ C : Tensor3 ℝ W H L,
        cSubproblemObj M R μ X Y G_var M_dual C_opt ≤ cSubproblemObj M R μ X Y G_var M_dual C := by
  intro C_opt
  have hstat : IsSylvesterStationaryC M R μ X Y G_var M_dual C_opt := by
    dsimp only [IsSylvesterStationaryC]
    have hunf :
        mode3Unfold C_opt =
          (sylvesterLinearEquiv M R hμ).symm (sylvesterQ3 M R μ X Y G_var M_dual) :=
      mode3Unfold_mode3Fold _
    rw [hunf]
    exact (sylvesterLinearEquiv M R hμ).apply_symm_apply _
  refine ⟨hstat, fun C ↦ ?_⟩
  have hsc := cSubproblem_strong_convexity M hR X Y G_var M_dual C_opt C hstat
  have hnonneg : 0 ≤ 3 * μ * frobNorm (C - C_opt) ^ 2 := by positivity
  linarith

end CSubproblemAndSylvester

section HSubproblemAndGSubproblem

variable {W H S w h s L N q : ℕ}

/-- Cluster-`n` proximal objective for the `H_t`-subproblem (`arXiv:2508.03049`, Eq. (25)):
`Ψ_{t,n}(H_t^n) = μ ‖H_t^n - (∇_t(G_t^n) - V_t^n/(2μ))‖_F^2 + α_t ‖H_t^n‖_{LTNN, ε}`. -/
noncomputable def hClusterSubproblemObj (α_t ε μ : ℝ) {K_n : ℕ}
    (Y_n H_n : Tensor3 ℝ K_n L q) : ℝ :=
  μ * frobNorm (H_n - Y_n) ^ 2 + α_t * ltnnNorm ε H_n

theorem hClusterSubproblemObj_def (α_t ε μ : ℝ) {K_n : ℕ}
    (Y_n H_n : Tensor3 ℝ K_n L q) :
    hClusterSubproblemObj α_t ε μ Y_n H_n =
      μ * frobNorm (H_n - Y_n) ^ 2 + α_t * ltnnNorm ε H_n := rfl

/-- Fourier-domain stationary thresholding map `S̄_{LTNN}^{τ, ε}` applied entrywise along the
diagonal of each frontal slice (`arXiv:2508.03049`, Eq. (27)). -/
noncomputable def ltnnThreshFourierDiag (τ ε : ℝ) {I₁ I₂ I₃ : ℕ}
    (S_bar : Tensor3 ℂ I₁ I₂ I₃) : Tensor3 ℂ I₁ I₂ I₃ :=
  fun i j k ↦
    if (i : ℕ) = (j : ℕ) then
      (TubalTensor.logStatThresh τ ε (S_bar i j k).re : ℂ)
    else 0

/-- Fourier-domain global proximal diagonal shrinkage map using `TubalTensor.logGlobalProx`. -/
noncomputable def ltnnGlobalProxFourierDiag (τ ε : ℝ) {I₁ I₂ I₃ : ℕ}
    (S_bar : Tensor3 ℂ I₁ I₂ I₃) : Tensor3 ℂ I₁ I₂ I₃ :=
  fun i j k ↦
    if (i : ℕ) = (j : ℕ) then
      (TubalTensor.logGlobalProx τ ε (S_bar i j k).re : ℂ)
    else 0

/-- Closed-form t-SVD stationary thresholding operator `D_{LTNN}^{τ, ε}(Y) = U * S_{LTNN} * V^T`
from `arXiv:2508.03049`, Eqs. (26)–(27), evaluated on `canonicalRealTSVD Y`. -/
noncomputable def ltnnThreshUpdate {I₁ I₂ I₃ : ℕ} [NeZero I₃] (τ ε : ℝ)
    (Y : Tensor3 ℝ I₁ I₂ I₃) : Tensor3 ℝ I₁ I₂ I₃ :=
  let svd := canonicalRealTSVD Y
  let S_hat := ltnnThreshFourierDiag τ ε (mode3DFT (ofRealTensor svd.S))
  let S_real : Tensor3 ℝ I₁ I₂ I₃ := fun i j k ↦ (mode3IDFT S_hat i j k).re
  tProd svd.U (tProd S_real (tTranspose svd.V))

/-- Closed-form t-SVD global proximal operator using `TubalTensor.logGlobalProx` on
`canonicalRealTSVD Y`. -/
noncomputable def ltnnGlobalProxUpdate {I₁ I₂ I₃ : ℕ} [NeZero I₃] (τ ε : ℝ)
    (Y : Tensor3 ℝ I₁ I₂ I₃) : Tensor3 ℝ I₁ I₂ I₃ :=
  TubalTensor.ltnnProx τ ε Y

/-- **Slicewise singular-value global proximal optimality**: for `μ > 0`, `α_t ≥ 0`,
`ε > 0`, and `s ≥ 0`, `logGlobalProx (α_t / (2 * μ)) ε s` achieves the exact global minimum
of the per-slice proximal functional `μ (σ - s)^2 + α_t log(σ + ε)` over all `σ ≥ 0`
(after canceling the common `1 / q` Parseval factor). -/
theorem hClusterSubproblem_slice_optimality {α_t ε μ : ℝ}
    (hα : 0 ≤ α_t) (hε : 0 < ε) (hμ : 0 < μ) {s : ℝ} (hs : 0 ≤ s)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    let τ := α_t / (2 * μ)
    let σ_opt := TubalTensor.logGlobalProx τ ε s
    μ * (σ_opt - s) ^ 2 + α_t * Real.log (σ_opt + ε) ≤
      μ * (σ - s) ^ 2 + α_t * Real.log (σ + ε) := by
  intro τ σ_opt
  have hτ : 0 ≤ τ := div_nonneg hα (by positivity)
  have h1d := TubalTensor.logProxScalarObj_logGlobalProx_le hτ hε hs hσ
  rw [TubalTensor.logProxScalarObj_def, TubalTensor.logProxScalarObj_def] at h1d
  have hscale :
      μ * (2 * ((1 / 2 : ℝ) * (σ_opt - s) ^ 2 + τ * Real.log (σ_opt + ε))) ≤
        μ * (2 * ((1 / 2 : ℝ) * (σ - s) ^ 2 + τ * Real.log (σ + ε))) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ.le
  have hlhs :
      μ * (2 * ((1 / 2 : ℝ) * (σ_opt - s) ^ 2 + τ * Real.log (σ_opt + ε))) =
        μ * (σ_opt - s) ^ 2 + α_t * Real.log (σ_opt + ε) := by
    simp only [τ]; field_simp [hμ.ne']
  have hrhs :
      μ * (2 * ((1 / 2 : ℝ) * (σ - s) ^ 2 + τ * Real.log (σ + ε))) =
        μ * (σ - s) ^ 2 + α_t * Real.log (σ + ε) := by
    simp only [τ]; field_simp [hμ.ne']
  linarith

/-- Outside the non-convex phase-transition window `(2 √τ - ε, τ / ε)`, the closed-form
stationary thresholding formula (Eq. (27)) coincides identically with `logGlobalProx`
for `s ≥ 0`. -/
theorem ltnnThresh_eq_logGlobalProx_outside_phase_transition {τ ε s : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hs : 0 ≤ s)
    (hwindow : s ≤ 2 * Real.sqrt τ - ε ∨ τ / ε ≤ s) :
    TubalTensor.logStatThresh τ ε s = TubalTensor.logGlobalProx τ ε s :=
  TubalTensor.logStatThresh_eq_logGlobalProx hτ hε hs (Or.inr hwindow)

/-- **Global optimality of `ltnnGlobalProxUpdate` for the cluster `H_t`-subproblem**
(`arXiv:2508.03049`, Eqs. (24)–(25)): for `α_t ≥ 0`, `ε > 0`, `μ > 0`, and `[NeZero q]`,
`ltnnGlobalProxUpdate (α_t / (2 * μ)) ε Y_n` globally minimizes
`hClusterSubproblemObj α_t ε μ Y_n` over `Tensor3 ℝ K_n L q`. -/
theorem ltnnGlobalProxUpdate_is_minimizer {α_t ε μ : ℝ}
    (hα : 0 ≤ α_t) (hε : 0 < ε) (hμ : 0 < μ) {K_n : ℕ} [NeZero q]
    (Y_n H_n : Tensor3 ℝ K_n L q) :
    hClusterSubproblemObj α_t ε μ Y_n (ltnnGlobalProxUpdate (α_t / (2 * μ)) ε Y_n) ≤
      hClusterSubproblemObj α_t ε μ Y_n H_n := by
  have hτ : 0 ≤ α_t / (2 * μ) := div_nonneg hα (by positivity)
  have hprox := TubalTensor.frobNorm_sq_add_ltnnNorm_prox_le hτ hε Y_n H_n
  have hscaled := mul_le_mul_of_nonneg_left hprox (show (0 : ℝ) ≤ 2 * μ by positivity)
  have hL :
      2 * μ * ((1 / 2 : ℝ) * frobNorm (ltnnProx (α_t / (2 * μ)) ε Y_n - Y_n) ^ 2 +
          (α_t / (2 * μ)) * ltnnNorm ε (ltnnProx (α_t / (2 * μ)) ε Y_n)) =
        hClusterSubproblemObj α_t ε μ Y_n (ltnnGlobalProxUpdate (α_t / (2 * μ)) ε Y_n) := by
    rw [ltnnGlobalProxUpdate, hClusterSubproblemObj_def]
    field_simp [hμ.ne']
  have hR :
      2 * μ * ((1 / 2 : ℝ) * frobNorm (H_n - Y_n) ^ 2 +
          (α_t / (2 * μ)) * ltnnNorm ε H_n) =
        hClusterSubproblemObj α_t ε μ Y_n H_n := by
    rw [hClusterSubproblemObj_def]
    field_simp [hμ.ne']
  linarith

/-- Outside the non-convex phase-transition window across every Fourier singular value of `Y`,
`ltnnThreshUpdate τ ε Y` coincides identically with `ltnnGlobalProxUpdate τ ε Y`. -/
theorem ltnnThreshUpdate_eq_ltnnGlobalProxUpdate {I₁ I₂ I₃ : ℕ} [NeZero I₃]
    {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (Y : Tensor3 ℝ I₁ I₂ I₃)
    (hwindow : ∀ (k : Fin I₃) (j : Fin (min I₁ I₂)),
      let s := (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues j
      s ≤ 2 * Real.sqrt τ - ε ∨ τ / ε ≤ s) :
    ltnnThreshUpdate τ ε Y = ltnnGlobalProxUpdate τ ε Y := by
  let svd := canonicalRealTSVD Y
  have hS_hat :
      ltnnThreshFourierDiag τ ε (mode3DFT (ofRealTensor svd.S)) =
        fun (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) ↦
          if (i : ℕ) = (j : ℕ) then
            (TubalTensor.logGlobalProx τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ)
          else 0 := by
    ext i j k
    change (if (i : ℕ) = (j : ℕ) then
        (TubalTensor.logStatThresh τ ε (mode3DFT (ofRealTensor svd.S) i j k).re : ℂ) else 0) = _
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hl : (i : ℕ) < min I₁ I₂ := lt_min i.isLt (hij ▸ j.isLt)
      let l : Fin (min I₁ I₂) := ⟨i, hl⟩
      have hre : (mode3DFT (ofRealTensor svd.S) i j k).re =
          (Matrix.toEuclideanLin
            (frontalSlice (mode3DFT (ofRealTensor Y)) k)).singularValues l := by
        change (frontalSlice (mode3DFT (ofRealTensor svd.S)) k i j).re = _
        rw [frontalSlice_mode3DFT_canonicalRealTSVD_S Y k i j]
        simp only [hij, ↓reduceIte, Complex.ofReal_re]
        exact congrArg _ hij.symm
      have hwin := hwindow k l
      rw [← hre] at hwin
      have hnn : 0 ≤ (mode3DFT (ofRealTensor svd.S) i j k).re := by
        rw [hre]; exact LinearMap.singularValues_nonneg _ _
      simp only [hij, ↓reduceIte,
        ltnnThresh_eq_logGlobalProx_outside_phase_transition hτ hε hnn hwin]
    · simp only [hij, ↓reduceIte]
  rw [ltnnThreshUpdate, hS_hat, ltnnGlobalProxUpdate, ltnnProx_eq_tProd]

/-- **Strict global suboptimality counterexample for Eq. (26)–(27) (`arXiv:2508.03049`,
`revised_manuscript.tex:495-513`)**: on the `1 × 1 × 1` tensor `Y_n ≡ 2` with the paper's
parameter `ε = 10⁻⁸`, `α_t = 1 / 2`, `μ = 1` (`τ = α_t / (2 μ) = 1 / 4`), the zero tensor
`0` achieves strictly lower `hClusterSubproblemObj` cost than `ltnnThreshUpdate (1 / 4) ε Y_n`. -/
theorem ltnnThreshUpdate_suboptimal_counterexample :
    let Y_n : Tensor3 ℝ 1 1 1 := fun _ _ _ ↦ 2
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 8
    hClusterSubproblemObj (1 / 2 : ℝ) ε 1 Y_n (0 : Tensor3 ℝ 1 1 1) <
      hClusterSubproblemObj (1 / 2 : ℝ) ε 1 Y_n
        (ltnnThreshUpdate (1 / 4 : ℝ) ε Y_n) := by
  intro Y_n ε
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hε2 : ε ^ 2 ≤ 1 / 4 := by dsimp [ε]; norm_num
  let σ₀ : ℝ := TubalTensor.logStatThresh (1 / 4) ε 2
  have hσ₀_nonneg : 0 ≤ σ₀ :=
    TubalTensor.logStatThresh_nonneg hε_pos (Or.inr hε2) (by norm_num)
  have hY_slice : frontalSlice (mode3DFT (ofRealTensor Y_n)) (0 : Fin 1) =
      Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℂ) := by
    rw [frontalSlice_mode3DFT_eq_fft3]
    ext i j
    rw [Matrix.TProduct.fft3_apply, Matrix.of_apply, Fintype.sum_unique]
    simp [Y_n]
  have hY_sv : ∀ j : Fin 1,
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor Y_n)) 0)).singularValues j = 2 := by
    intro j
    have hfact :
        frontalSlice (mode3DFT (ofRealTensor Y_n)) (0 : Fin 1) =
          (1 : Matrix (Fin 1) (Fin 1) ℂ) *
            (Matrix.of fun (i l : Fin 1) ↦
              if (i : ℕ) = (l : ℕ) then ((2 : ℝ) : ℂ) else 0) *
            (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
      rw [hY_slice]; ext a b
      have ha : a = 0 := Fin.eq_zero a
      have hb : b = 0 := Fin.eq_zero b
      subst ha; subst hb; simp
    exact Matrix.TProduct.singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
      _ (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl)
      (fun l hl ↦ absurd l.isLt (by omega)) 1 1 hfact j
  have hsv0 :
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor Y_n)) (0 : Fin 1))).singularValues 0 = 2 := by
    simpa using hY_sv 0
  have hF0 : frobNorm ((0 : Tensor3 ℝ 1 1 1) - Y_n) ^ 2 = 4 := by
    rw [frobNorm_sq, RCLike.re_to_real, frobInner_def]
    simp [Y_n]
    norm_num
  have hL0 : ltnnNorm ε (0 : Tensor3 ℝ 1 1 1) = Real.log ε := by
    rw [ltnnNorm_zero (by decide)]
    simp
  have hObj0 : hClusterSubproblemObj (1 / 2 : ℝ) ε 1 Y_n 0 =
      2 * TubalTensor.logProxScalarObj (1 / 4) ε 2 0 := by
    rw [hClusterSubproblemObj_def, hF0, hL0, TubalTensor.logProxScalarObj_def, zero_add]
    ring
  have hmin : ∀ g : Fin (min 1 1) → ℝ,
      (∑ l : Fin (min 1 1), g l) = g ⟨0, by decide⟩ := fun g ↦
    Finset.sum_eq_single ⟨0, by decide⟩ (fun x _ hx ↦ absurd (Fin.ext (by omega)) hx) (by simp)
  let svd := canonicalRealTSVD Y_n
  let S_hat := ltnnThreshFourierDiag (1 / 4) ε (mode3DFT (ofRealTensor svd.S))
  let S_real : Tensor3 ℝ 1 1 1 := fun i j k ↦ (mode3IDFT S_hat i j k).re
  have hF_stat : frobNorm (ltnnThreshUpdate (1 / 4) ε Y_n - Y_n) ^ 2 = (σ₀ - 2) ^ 2 := by
    have hdiag := frobNorm_tProd_canonicalRealTSVD_diagMap_sub_sq
      (TubalTensor.logStatThresh (1 / 4) ε) Y_n
    change frobNorm (ltnnThreshUpdate (1 / 4) ε Y_n - Y_n) ^ 2 = _ at hdiag
    rw [hdiag, Fin.sum_univ_one, hmin]
    simp [hsv0, σ₀]
  have hD : ∀ (k : Fin 1) (i j : Fin 1),
      frontalSlice (mode3DFT (ofRealTensor S_real)) k i j =
        if (i : ℕ) = (j : ℕ) then ((σ₀ : ℝ) : ℂ) else 0 := by
    intro k i j
    have hdm := mode3DFT_ofReal_mode3IDFT_diagMap (TubalTensor.logStatThresh (1 / 4) ε) Y_n
    change mode3DFT (ofRealTensor S_real) = S_hat at hdm
    rw [frontalSlice_apply, hdm]
    have hk : k = 0 := Fin.eq_zero k
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hk; subst hi; subst hj
    change (if (0 : ℕ) = 0 then
        (TubalTensor.logStatThresh (1 / 4) ε
          (frontalSlice (mode3DFT (ofRealTensor svd.S)) 0 0 0).re : ℂ) else 0) = _
    rw [frontalSlice_mode3DFT_canonicalRealTSVD_S Y_n 0 0 0]
    simp [hsv0, σ₀]
  have hsv_stat : ∀ (k j : Fin 1),
      (Matrix.toEuclideanLin
        (frontalSlice (mode3DFT (ofRealTensor (ltnnThreshUpdate (1 / 4) ε Y_n))) k)).singularValues
          j = σ₀ := by
    intro k j
    exact singularValues_frontalSlice_mode3DFT_tSVD_diag svd.orth_U svd.orth_V S_real
      (fun _ _ ↦ σ₀) (fun _ _ ↦ hσ₀_nonneg) (fun _ _ _ _ ↦ le_rfl)
      (fun _ l hl ↦ absurd l.isLt (by omega)) hD k j
  have hsv_stat0 :
      (Matrix.toEuclideanLin (frontalSlice
        (mode3DFT (ofRealTensor (ltnnThreshUpdate (1 / 4) ε Y_n))) 0)).singularValues 0 =
        σ₀ := by
    simpa using hsv_stat 0 0
  have hL_stat : ltnnNorm ε (ltnnThreshUpdate (1 / 4) ε Y_n) = Real.log (σ₀ + ε) := by
    rw [ltnnNorm_def, Fin.sum_univ_one, hmin]
    dsimp only [Fin.val_mk]
    rw [hsv_stat0]
    simp
  have hObj_stat : hClusterSubproblemObj (1 / 2 : ℝ) ε 1 Y_n
      (ltnnThreshUpdate (1 / 4 : ℝ) ε Y_n) =
      2 * TubalTensor.logProxScalarObj (1 / 4) ε 2 σ₀ := by
    rw [hClusterSubproblemObj_def, hF_stat, hL_stat, TubalTensor.logProxScalarObj_def]
    ring
  rw [hObj0, hObj_stat]
  have hce := TubalTensor.logProxScalarObj_zero_lt_logStatThresh_quarter_ten_inv_pow_eight
  change TubalTensor.logProxScalarObj (1 / 4) ε 2 0 <
    TubalTensor.logProxScalarObj (1 / 4) ε 2 σ₀ at hce
  linarith

/-- Global proximal minimality condition for the `H_t`-subproblem (`arXiv:2508.03049`,
Eqs. (20) & (24)–(25)). -/
def IsHSubproblemMinimizer (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε μ : ℝ)
    (G_var : Fin 3 → Tensor3 ℝ W H L)
    (V_dual H_next : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q) : Prop :=
  ∀ (t : Fin 3) (n : Fin N) (H_n : Tensor3 ℝ (G.clusterSize n) L q),
    let Y_n := modeGrad t (extractGroupTensor G (G_var t) n) - ((2 * μ)⁻¹) • V_dual t n
    hClusterSubproblemObj (α t) ε μ Y_n (H_next t n) ≤
      hClusterSubproblemObj (α t) ε μ Y_n H_n

/-- Quadratic variational objective of the `G_t`-subproblem (`arXiv:2508.03049`, Eq. (28)):
`Ψ_G(G_t) = μ ‖G_t - C^{k+1} + M_t^k/(2μ)‖_F^2 + μ ‖H_t^{k+1} - ∇_t(G_t) + V_t^k/(2μ)‖_F^2`. -/
noncomputable def gSubproblemObj (μ : ℝ) (t : Fin 3)
    (C M_t H_t V_t G_t : Tensor3 ℝ W H L) : ℝ :=
  μ * frobNorm (G_t - C + ((2 * μ)⁻¹) • M_t) ^ 2 +
    μ * frobNorm (H_t - modeGrad t G_t + ((2 * μ)⁻¹) • V_t) ^ 2

/-- Closed-form Helmholtz inverse solution `G_t^{k+1}` of Eq. (29)–(30) (`arXiv:2508.03049`,
Section 3.4.3):
`G_t^{k+1} = (I + ∇_t^T ∇_t)^{-1}(C^{k+1} - M_t^k/(2μ) + ∇_t^T(H_t^{k+1} + V_t^k/(2μ)))`. -/
noncomputable def gSubproblemUpdate (μ : ℝ) (t : Fin 3)
    (C M_t H_t V_t : Tensor3 ℝ W H L) : Tensor3 ℝ W H L :=
  (helmholtzLinearEquiv t W H L).symm
    ((C - ((2 * μ)⁻¹) • M_t) + modeGradTranspose t (H_t + ((2 * μ)⁻¹) • V_t))

/-- **Exact quadratic variational optimality of the `G_t` Helmholtz update** (`arXiv:2508.03049`,
Eqs. (28)–(30)): for `μ > 0`, `G_opt = gSubproblemUpdate μ t C M_t H_t V_t` satisfies
`Ψ_G(G_t) - Ψ_G(G_opt) = μ (‖G_t - G_opt‖_F^2 + ‖∇_t(G_t - G_opt)‖_F^2) ≥ μ ‖G_t - G_opt‖_F^2`. -/
theorem gSubproblemUpdate_optimality {μ : ℝ} (hμ : 0 < μ) (t : Fin 3)
    (C M_t H_t V_t G_t : Tensor3 ℝ W H L) :
    let G_opt := gSubproblemUpdate μ t C M_t H_t V_t
    gSubproblemObj μ t C M_t H_t V_t G_t - gSubproblemObj μ t C M_t H_t V_t G_opt =
      μ * (frobNorm (G_t - G_opt) ^ 2 + frobNorm (modeGrad t (G_t - G_opt)) ^ 2) := by
  intro G_opt
  set A : Tensor3 ℝ W H L := C - ((2 * μ)⁻¹) • M_t
  set B : Tensor3 ℝ W H L := H_t + ((2 * μ)⁻¹) • V_t
  have h1 : ∀ Z : Tensor3 ℝ W H L, Z - C + ((2 * μ)⁻¹) • M_t = Z - A := fun Z ↦ by
    ext i j k; simp [A]; ring
  have h2 : ∀ Z : Tensor3 ℝ W H L, H_t - modeGrad t Z + ((2 * μ)⁻¹) • V_t = B - modeGrad t Z :=
    fun Z ↦ by ext i j k; simp [B]; ring
  have hobj : ∀ Z : Tensor3 ℝ W H L,
      gSubproblemObj μ t C M_t H_t V_t Z =
        μ * frobNorm (Z - A) ^ 2 + μ * frobNorm (B - modeGrad t Z) ^ 2 := fun Z ↦ by
    simp only [gSubproblemObj, h1, h2]
  rw [hobj G_t, hobj G_opt]
  have hv := helmholtz_variational_optimality hμ t A B G_t
  change μ * frobNorm (G_t - A) ^ 2 + μ * frobNorm (B - modeGrad t G_t) ^ 2 =
    μ * frobNorm (G_opt - A) ^ 2 + μ * frobNorm (B - modeGrad t G_opt) ^ 2 +
      μ * (frobNorm (G_t - G_opt) ^ 2 + frobNorm (modeGrad t (G_t - G_opt)) ^ 2) at hv
  linarith

/-- Cluster-split `G_t`-subproblem objective in the augmented Lagrangian (Eqs. (19)–(20)). -/
noncomputable def gSplitSubproblemObj (G : PatchClustering W H L N q) (μ : ℝ) (t : Fin 3)
    (C M_t : Tensor3 ℝ W H L) (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_t : Tensor3 ℝ W H L) : ℝ :=
  μ * frobNorm (G_t - C + ((2 * μ)⁻¹) • M_t) ^ 2 +
    μ * ∑ n : Fin N,
      frobNorm (H_t n - modeGrad t (extractGroupTensor G G_t n) + ((2 * μ)⁻¹) • V_t n) ^ 2

theorem gSplitSubproblemObj_def (G : PatchClustering W H L N q) (μ : ℝ) (t : Fin 3)
    (C M_t : Tensor3 ℝ W H L) (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_t : Tensor3 ℝ W H L) :
    gSplitSubproblemObj G μ t C M_t H_t V_t G_t =
      μ * frobNorm (G_t - C + ((2 * μ)⁻¹) • M_t) ^ 2 +
        μ * ∑ n : Fin N,
          frobNorm (H_t n - modeGrad t (extractGroupTensor G G_t n) + ((2 * μ)⁻¹) • V_t n) ^ 2 :=
  rfl

/-- Global minimality condition for the cluster-split `G_t`-subproblem (Eq. (20)). -/
def IsGSubproblemMinimizer (G : PatchClustering W H L N q) (μ : ℝ)
    (C_next : Tensor3 ℝ W H L) (M_dual : Fin 3 → Tensor3 ℝ W H L)
    (H_next V_dual : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_next : Fin 3 → Tensor3 ℝ W H L) : Prop :=
  ∀ (t : Fin 3) (G_t : Tensor3 ℝ W H L),
    gSplitSubproblemObj G μ t C_next (M_dual t) (H_next t) (V_dual t) (G_next t) ≤
      gSplitSubproblemObj G μ t C_next (M_dual t) (H_next t) (V_dual t) G_t

private lemma extractGroupTensor_add (G : PatchClustering W H L N q) (A B : Tensor3 ℝ W H L)
    (n : Fin N) :
    extractGroupTensor G (A + B) n = extractGroupTensor G A n + extractGroupTensor G B n := rfl

private lemma extractGroupTensor_smul (G : PatchClustering W H L N q) (c : ℝ)
    (A : Tensor3 ℝ W H L) (n : Fin N) :
    extractGroupTensor G (c • A) n = c • extractGroupTensor G A n := rfl

private lemma modeGrad_add {I₁ I₂ I₃ : ℕ} (t : Fin 3) (A B : Tensor3 ℝ I₁ I₂ I₃) :
    modeGrad t (A + B) = modeGrad t A + modeGrad t B := by
  ext p l r
  fin_cases t
  · change modeGrad 0 (A + B) p l r = modeGrad 0 A p l r + modeGrad 0 B p l r
    simp only [modeGrad_zero, mode1Prod_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · change modeGrad 1 (A + B) p l r = modeGrad 1 A p l r + modeGrad 1 B p l r
    simp only [modeGrad_one, mode2Prod_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · change modeGrad 2 (A + B) p l r = modeGrad 2 A p l r + modeGrad 2 B p l r
    simp only [modeGrad_two, mode3Prod_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma modeGrad_smul {I₁ I₂ I₃ : ℕ} (t : Fin 3) (c : ℝ) (A : Tensor3 ℝ I₁ I₂ I₃) :
    modeGrad t (c • A) = c • modeGrad t A := by
  ext p l r
  fin_cases t
  · change modeGrad 0 (c • A) p l r = c * modeGrad 0 A p l r
    simp only [modeGrad_zero, mode1Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGrad 1 (c • A) p l r = c * modeGrad 1 A p l r
    simp only [modeGrad_one, mode2Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGrad 2 (c • A) p l r = c * modeGrad 2 A p l r
    simp only [modeGrad_two, mode3Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma modeGradTranspose_add {I₁ I₂ I₃ : ℕ} (t : Fin 3) (A B : Tensor3 ℝ I₁ I₂ I₃) :
    modeGradTranspose t (A + B) = modeGradTranspose t A + modeGradTranspose t B := by
  ext p l r
  fin_cases t
  · change modeGradTranspose 0 (A + B) p l r =
      modeGradTranspose 0 A p l r + modeGradTranspose 0 B p l r
    simp only [modeGradTranspose_zero, mode1Prod_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  · change modeGradTranspose 1 (A + B) p l r =
      modeGradTranspose 1 A p l r + modeGradTranspose 1 B p l r
    simp only [modeGradTranspose_one, mode2Prod_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  · change modeGradTranspose 2 (A + B) p l r =
      modeGradTranspose 2 A p l r + modeGradTranspose 2 B p l r
    simp only [modeGradTranspose_two, mode3Prod_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]

private lemma modeGradTranspose_smul {I₁ I₂ I₃ : ℕ} (t : Fin 3) (c : ℝ)
    (A : Tensor3 ℝ I₁ I₂ I₃) :
    modeGradTranspose t (c • A) = c • modeGradTranspose t A := by
  ext p l r
  fin_cases t
  · change modeGradTranspose 0 (c • A) p l r = c * modeGradTranspose 0 A p l r
    simp only [modeGradTranspose_zero, mode1Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGradTranspose 1 (c • A) p l r = c * modeGradTranspose 1 A p l r
    simp only [modeGradTranspose_one, mode2Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · change modeGradTranspose 2 (c • A) p l r = c * modeGradTranspose 2 A p l r
    simp only [modeGradTranspose_two, mode3Prod_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma patchEmbeddingAdjoint_add (G : PatchClustering W H L N q) (n : Fin N)
    (A B : Tensor3 ℝ (G.clusterSize n) L q) :
    patchEmbeddingAdjoint G n (A + B) =
      patchEmbeddingAdjoint G n A + patchEmbeddingAdjoint G n B := by
  ext i j l
  simp only [patchEmbeddingAdjoint_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring

private lemma patchEmbeddingAdjoint_smul (G : PatchClustering W H L N q) (n : Fin N) (c : ℝ)
    (A : Tensor3 ℝ (G.clusterSize n) L q) :
    patchEmbeddingAdjoint G n (c • A) = c • patchEmbeddingAdjoint G n A := by
  ext i j l
  simp only [patchEmbeddingAdjoint_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring

private noncomputable def gSplitResidual (G : PatchClustering W H L N q) (μ : ℝ) (t : Fin 3)
    (C_next M_t : Tensor3 ℝ W H L) (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_opt : Tensor3 ℝ W H L) : Tensor3 ℝ W H L :=
  (G_opt - C_next + ((2 * μ)⁻¹) • M_t) +
    ∑ n : Fin N,
      patchEmbeddingAdjoint G n
        (modeGradTranspose t
          (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n))

private lemma gSplitSubproblemObj_add_smul_sub (G : PatchClustering W H L N q) (μ : ℝ) (t : Fin 3)
    (C_next M_t : Tensor3 ℝ W H L) (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_opt D : Tensor3 ℝ W H L) (s : ℝ) :
    gSplitSubproblemObj G μ t C_next M_t H_t V_t (G_opt + s • D) -
      gSplitSubproblemObj G μ t C_next M_t H_t V_t G_opt =
      2 * μ * s * frobInner (gSplitResidual G μ t C_next M_t H_t V_t G_opt) D +
        μ * s ^ 2 *
          (frobNorm D ^ 2 + ∑ n : Fin N,
            frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2) := by
  set R_res := gSplitResidual G μ t C_next M_t H_t V_t G_opt
  have hA :
      frobNorm ((G_opt + s • D) - C_next + ((2 * μ)⁻¹) • M_t) ^ 2 =
        frobNorm (G_opt - C_next + ((2 * μ)⁻¹) • M_t) ^ 2 +
          2 * s * frobInner (G_opt - C_next + ((2 * μ)⁻¹) • M_t) D +
          s ^ 2 * frobNorm D ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq, frobNorm_sq, RCLike.re_to_real, RCLike.re_to_real,
      RCLike.re_to_real, frobInner_def, frobInner_def, frobInner_def, frobInner_def]
    simp only [star_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hB : ∀ n : Fin N,
      frobNorm (H_t n - modeGrad t (extractGroupTensor G (G_opt + s • D) n) +
          ((2 * μ)⁻¹) • V_t n) ^ 2 =
        frobNorm (H_t n - modeGrad t (extractGroupTensor G G_opt n) +
            ((2 * μ)⁻¹) • V_t n) ^ 2 +
          2 * s * frobInner (patchEmbeddingAdjoint G n
            (modeGradTranspose t
              (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n))) D +
          s ^ 2 * frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2 := fun n ↦ by
    have hlin :
        modeGrad t (extractGroupTensor G (G_opt + s • D) n) =
          modeGrad t (extractGroupTensor G G_opt n) +
            s • modeGrad t (extractGroupTensor G D n) := by
      rw [extractGroupTensor_add, extractGroupTensor_smul, modeGrad_add, modeGrad_smul]
    have hadj :
        frobInner (patchEmbeddingAdjoint G n
          (modeGradTranspose t
            (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n))) D =
        frobInner (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n)
          (modeGrad t (extractGroupTensor G D n)) := by
      have hs1 :
          frobInner (patchEmbeddingAdjoint G n
            (modeGradTranspose t
              (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n))) D =
          frobInner D (patchEmbeddingAdjoint G n
            (modeGradTranspose t
              (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n))) := by
        simp only [frobInner_def, star_trivial]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [hs1, ← frobInner_extractGroup_left, ← frobInner_modeGrad_left]
      simp only [frobInner_def, star_trivial]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hlin, hadj, frobNorm_sq, frobNorm_sq, frobNorm_sq, RCLike.re_to_real,
      RCLike.re_to_real, RCLike.re_to_real, frobInner_def, frobInner_def, frobInner_def,
      frobInner_def]
    simp only [star_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  have hR_inner :
      frobInner R_res D =
        frobInner (G_opt - C_next + ((2 * μ)⁻¹) • M_t) D +
          ∑ n : Fin N, frobInner (patchEmbeddingAdjoint G n
            (modeGradTranspose t
              (modeGrad t (extractGroupTensor G G_opt n) - H_t n -
                ((2 * μ)⁻¹) • V_t n))) D := by
    simp only [R_res, gSplitResidual, frobInner_def, star_trivial, Pi.add_apply,
      Finset.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  simp only [gSplitSubproblemObj]
  rw [hA]
  simp_rw [hB, Finset.sum_add_distrib, ← Finset.mul_sum, hR_inner]
  ring

/-- Normal equation satisfied by any global minimizer `G_t^{k+1}` of `gSplitSubproblemObj`
for `μ > 0`:
`G_t^{k+1} - C^{k+1} + M_t^k/(2μ) + ∑_{n=1}^N P_n^T(∇_t^T(∇_t(P_n(G_t^{k+1})) - H_t^{n,k+1} -
V_t^{n,k}/(2μ))) = 0`. -/
theorem gSplitSubproblem_normal_eq (G : PatchClustering W H L N q) {μ : ℝ} (hμ : 0 < μ)
    (t : Fin 3) (C_next M_t : Tensor3 ℝ W H L)
    (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q)
    (G_opt : Tensor3 ℝ W H L)
    (hmin : ∀ G_t : Tensor3 ℝ W H L,
      gSplitSubproblemObj G μ t C_next M_t H_t V_t G_opt ≤
        gSplitSubproblemObj G μ t C_next M_t H_t V_t G_t) :
    (G_opt - C_next + ((2 * μ)⁻¹) • M_t) +
      ∑ n : Fin N,
        patchEmbeddingAdjoint G n
          (modeGradTranspose t
            (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n)) = 0 := by
  set R_res : Tensor3 ℝ W H L := gSplitResidual G μ t C_next M_t H_t V_t G_opt
  have hinner_zero : ∀ D : Tensor3 ℝ W H L, frobInner R_res D = 0 := by
    intro D
    set Q_coef : ℝ :=
      frobNorm D ^ 2 + ∑ n : Fin N, frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2
    have hQ_nonneg : 0 ≤ Q_coef :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hpoly : ∀ s : ℝ, 0 ≤ 2 * frobInner R_res D * s + Q_coef * s ^ 2 := fun s ↦ by
      have hge := sub_nonneg.2 (hmin (G_opt + s • D))
      rw [gSplitSubproblemObj_add_smul_sub] at hge
      have hfact :
          2 * μ * s * frobInner R_res D + μ * s ^ 2 * Q_coef =
            μ * (2 * frobInner R_res D * s + Q_coef * s ^ 2) := by ring
      rw [hfact] at hge
      exact nonneg_of_mul_nonneg_right hge hμ
    by_contra hne
    have htest := hpoly (-(frobInner R_res D) / (Q_coef + 1))
    have hQ1_pos : 0 < Q_coef + 1 := by linarith
    have hsq_pos : 0 < frobInner R_res D ^ 2 := sq_pos_of_ne_zero hne
    have hlt : 2 * frobInner R_res D * (-(frobInner R_res D) / (Q_coef + 1)) +
        Q_coef * (-(frobInner R_res D) / (Q_coef + 1)) ^ 2 < 0 := by
      have hid :
          2 * frobInner R_res D * (-(frobInner R_res D) / (Q_coef + 1)) +
              Q_coef * (-(frobInner R_res D) / (Q_coef + 1)) ^ 2 =
            -(frobInner R_res D ^ 2 * (Q_coef + 2)) / (Q_coef + 1) ^ 2 := by
        field_simp [hQ1_pos.ne']; ring
      rw [hid]
      exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hQ1_pos)
    linarith
  have hself0 := hinner_zero R_res
  ext i j k
  have hsum0 : ∑ a : Fin W, ∑ b : Fin H, ∑ c : Fin L, R_res a b c ^ 2 = 0 := by
    simpa [frobInner_def, sq] using hself0
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1
    hsum0 i (Finset.mem_univ i)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1 hi0 j (Finset.mem_univ j)
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).1
    hj0 k (Finset.mem_univ k)
  exact sq_eq_zero_iff.1 hk0

/-- Cluster-coupled Helmholtz linear operator
`D ↦ D + ∑_{n=1}^N P_n^T(∇_t^T(∇_t(P_n(D))))` on `Tensor3 ℝ W H L`. -/
def gSplitLinearMap (G : PatchClustering W H L N q) (t : Fin 3) :
    Tensor3 ℝ W H L →ₗ[ℝ] Tensor3 ℝ W H L where
  toFun D := D + ∑ n : Fin N,
    patchEmbeddingAdjoint G n (modeGradTranspose t (modeGrad t (extractGroupTensor G D n)))
  map_add' A B := by
    simp only [extractGroupTensor_add, modeGrad_add, modeGradTranspose_add,
      patchEmbeddingAdjoint_add, Finset.sum_add_distrib]
    abel
  map_smul' c A := by
    simp only [RingHom.id_apply, extractGroupTensor_smul, modeGrad_smul,
      modeGradTranspose_smul, patchEmbeddingAdjoint_smul, ← Finset.smul_sum, smul_add]

private lemma frobInner_gSplitLinearMap_self (G : PatchClustering W H L N q) (t : Fin 3)
    (D : Tensor3 ℝ W H L) :
    frobInner D (gSplitLinearMap G t D) =
      frobNorm D ^ 2 + ∑ n : Fin N, frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2 := by
  have hadd :
      frobInner D (gSplitLinearMap G t D) =
        frobInner D D +
          ∑ n : Fin N, frobInner D (patchEmbeddingAdjoint G n
            (modeGradTranspose t (modeGrad t (extractGroupTensor G D n)))) := by
    simp only [gSplitLinearMap, LinearMap.coe_mk, AddHom.coe_mk, frobInner_def, star_trivial,
      Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hadd, frobNorm_sq, RCLike.re_to_real]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← frobInner_extractGroup_left, ← frobInner_modeGrad_left, frobNorm_sq, RCLike.re_to_real]

/-- The cluster-coupled Helmholtz operator `gSplitLinearMap G t` is a linear automorphism of
`Tensor3 ℝ W H L`, guaranteeing existence and uniqueness of the `G_t`-subproblem update
(`arXiv:2508.03049`, Eqs. (20) & (28)–(30)). -/
noncomputable def gSplitLinearEquiv (G : PatchClustering W H L N q) (t : Fin 3) :
    Tensor3 ℝ W H L ≃ₗ[ℝ] Tensor3 ℝ W H L :=
  LinearEquiv.ofInjectiveEndo (gSplitLinearMap G t) fun A B hAB ↦ by
    set D : Tensor3 ℝ W H L := A - B
    have hD0 : gSplitLinearMap G t D = 0 := by rw [map_sub, hAB, sub_self]
    have hinner : frobInner D (gSplitLinearMap G t D) = 0 := by
      rw [hD0]
      simp [frobInner_def]
    rw [frobInner_gSplitLinearMap_self] at hinner
    have hsum_nn : 0 ≤ ∑ n : Fin N, frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD_norm : frobNorm D ^ 2 = 0 := by nlinarith [sq_nonneg (frobNorm D)]
    have hD_sq0 : frobInner D D = 0 := by
      rw [frobNorm_sq, RCLike.re_to_real] at hD_norm
      exact hD_norm
    have hsum0 : ∑ i : Fin W, ∑ j : Fin H, ∑ l : Fin L, D i j l ^ 2 = 0 := by
      simpa [frobInner_def, star_trivial, sq] using hD_sq0
    ext i j l
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1
      hsum0 i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun c _ ↦ sq_nonneg _).1 hi0 j (Finset.mem_univ j)
    have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).1
      hj0 l (Finset.mem_univ l)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hl0)

/-- Exact closed-form cluster-coupled Helmholtz update `G_t^{k+1}` minimizing
`gSplitSubproblemObj` (`arXiv:2508.03049`, Eqs. (20) & (28)–(30)). -/
noncomputable def gSplitSubproblemUpdate (G : PatchClustering W H L N q) (μ : ℝ) (t : Fin 3)
    (C_next M_t : Tensor3 ℝ W H L) (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q) :
    Tensor3 ℝ W H L :=
  (gSplitLinearEquiv G t).symm
    ((C_next - ((2 * μ)⁻¹) • M_t) +
      ∑ n : Fin N, patchEmbeddingAdjoint G n (modeGradTranspose t (H_t n + ((2 * μ)⁻¹) • V_t n)))

/-- **Stationarity and strong-convexity optimality of `gSplitSubproblemUpdate`**: for `μ > 0`,
`G_opt = gSplitSubproblemUpdate G μ t C_next M_t H_t V_t` satisfies the cluster-adjoint normal
equation and `gSplitSubproblemObj ... G_t - gSplitSubproblemObj ... G_opt ≥ μ ‖G_t - G_opt‖_F^2`
for all `G_t`. -/
theorem gSplitSubproblemUpdate_is_unique_minimizer (G : PatchClustering W H L N q)
    {μ : ℝ} (hμ : 0 < μ) (t : Fin 3) (C_next M_t : Tensor3 ℝ W H L)
    (H_t V_t : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q) :
    let G_opt := gSplitSubproblemUpdate G μ t C_next M_t H_t V_t
    ((G_opt - C_next + ((2 * μ)⁻¹) • M_t) +
      ∑ n : Fin N, patchEmbeddingAdjoint G n
        (modeGradTranspose t
          (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n)) = 0) ∧
      ∀ G_t : Tensor3 ℝ W H L,
        gSplitSubproblemObj G μ t C_next M_t H_t V_t G_t -
          gSplitSubproblemObj G μ t C_next M_t H_t V_t G_opt ≥
          μ * frobNorm (G_t - G_opt) ^ 2 := by
  intro G_opt
  have hlin_app :
      gSplitLinearMap G t G_opt =
        (C_next - ((2 * μ)⁻¹) • M_t) +
          ∑ n : Fin N,
            patchEmbeddingAdjoint G n (modeGradTranspose t (H_t n + ((2 * μ)⁻¹) • V_t n)) :=
    (gSplitLinearEquiv G t).apply_symm_apply _
  have hres0 : gSplitResidual G μ t C_next M_t H_t V_t G_opt = 0 := by
    have hsplit : ∀ n : Fin N,
        patchEmbeddingAdjoint G n (modeGradTranspose t
          (modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n)) =
          patchEmbeddingAdjoint G n
              (modeGradTranspose t (modeGrad t (extractGroupTensor G G_opt n))) -
            patchEmbeddingAdjoint G n (modeGradTranspose t (H_t n + ((2 * μ)⁻¹) • V_t n)) := by
      intro n
      have harg :
          modeGrad t (extractGroupTensor G G_opt n) - H_t n - ((2 * μ)⁻¹) • V_t n =
            modeGrad t (extractGroupTensor G G_opt n) + -(H_t n + ((2 * μ)⁻¹) • V_t n) := by
        ext i j l; simp; ring
      have hneg1 : ∀ Z : Tensor3 ℝ (G.clusterSize n) L q,
          modeGradTranspose t (-Z) = -modeGradTranspose t Z := fun Z ↦ by
        have h := modeGradTranspose_smul t (-1) Z
        simpa using h
      have hneg2 : ∀ Z : Tensor3 ℝ (G.clusterSize n) L q,
          patchEmbeddingAdjoint G n (-Z) = -patchEmbeddingAdjoint G n Z := fun Z ↦ by
        have h := patchEmbeddingAdjoint_smul G n (-1) Z
        simpa using h
      rw [harg, modeGradTranspose_add, hneg1, patchEmbeddingAdjoint_add, hneg2, ← sub_eq_add_neg]
    rw [gSplitResidual]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum_eq :
        (G_opt - C_next + ((2 * μ)⁻¹) • M_t) +
          (∑ n : Fin N, patchEmbeddingAdjoint G n
            (modeGradTranspose t (modeGrad t (extractGroupTensor G G_opt n))) -
            ∑ n : Fin N, patchEmbeddingAdjoint G n
              (modeGradTranspose t (H_t n + ((2 * μ)⁻¹) • V_t n))) =
          gSplitLinearMap G t G_opt -
            ((C_next - ((2 * μ)⁻¹) • M_t) +
              ∑ n : Fin N, patchEmbeddingAdjoint G n
                (modeGradTranspose t (H_t n + ((2 * μ)⁻¹) • V_t n))) := by
      simp only [gSplitLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      abel
    rw [hsum_eq, hlin_app, sub_self]
  refine ⟨hres0, fun G_t ↦ ?_⟩
  set D : Tensor3 ℝ W H L := G_t - G_opt
  have hG_t : G_t = G_opt + (1 : ℝ) • D := by simp [D]
  have hdiff := gSplitSubproblemObj_add_smul_sub G μ t C_next M_t H_t V_t G_opt D 1
  rw [← hG_t, hres0] at hdiff
  have hzero_in : frobInner (0 : Tensor3 ℝ W H L) D = 0 := by simp [frobInner_def]
  rw [hzero_in, mul_zero, zero_add, one_pow, mul_one] at hdiff
  have hgrad_nn : 0 ≤ ∑ n : Fin N, frobNorm (modeGrad t (extractGroupTensor G D n)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [hμ]

/-- Dual multiplier update `V_t^{k+1} = V_t^k + 2 μ (H_t^{k+1} - ∇_t(G_t^{k+1}))`
(`arXiv:2508.03049`, Eq. (20)). -/
def vDualUpdate (G : PatchClustering W H L N q) (μ : ℝ)
    (V_t G_next H_next : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q) (t : Fin 3)
    (n : Fin N) : Tensor3 ℝ (G.clusterSize n) L q :=
  V_t n + (2 * μ) • (H_next n - modeGrad t (G_next n))

@[simp]
theorem vDualUpdate_apply (G : PatchClustering W H L N q) (μ : ℝ)
    (V_t G_next H_next : (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q) (t : Fin 3)
    (n : Fin N) (idx : Fin (G.clusterSize n)) (l : Fin L) (r : Fin q) :
    vDualUpdate G μ V_t G_next H_next t n idx l r =
      V_t n idx l r + 2 * μ * (H_next n idx l r - modeGrad t (G_next n) idx l r) := rfl

/-- Dual multiplier update `M_t^{k+1} = M_t^k + 2 μ (G_t^{k+1} - C^{k+1})`
(`arXiv:2508.03049`, Eq. (20)). -/
def mDualUpdate (μ : ℝ) (M_t G_next C_next : Tensor3 ℝ W H L) : Tensor3 ℝ W H L :=
  M_t + (2 * μ) • (G_next - C_next)

@[simp]
theorem mDualUpdate_apply (μ : ℝ) (M_t G_next C_next : Tensor3 ℝ W H L)
    (i : Fin W) (j : Fin H) (l : Fin L) :
    mDualUpdate μ M_t G_next C_next i j l =
      M_t i j l + 2 * μ * (G_next i j l - C_next i j l) := rfl

/-- Full multi-block ADMM iteration relation `(st_k, st_{k+1})` implementing Algorithm 1
(`arXiv:2508.03049`, Eq. (20)). -/
def IsADMMIterate (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (G : PatchClustering W H L N q)
    (α : Fin 3 → ℝ) (ε μ : ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (st_k st_next : ADMMState W H L G) : Prop :=
  IsSylvesterStationaryC M R μ X Y st_k.G_var st_k.M_dual st_next.C ∧
    IsHSubproblemMinimizer G α ε μ st_k.G_var st_k.V_dual st_next.H_var ∧
    IsGSubproblemMinimizer G μ st_next.C st_k.M_dual st_next.H_var st_k.V_dual st_next.G_var ∧
    (∀ (t : Fin 3) (n : Fin N),
      st_next.V_dual t n =
        vDualUpdate G μ (st_k.V_dual t) (fun m ↦ extractGroupTensor G (st_next.G_var t) m)
          (st_next.H_var t) t n) ∧
    (∀ t : Fin 3,
      st_next.M_dual t = mDualUpdate μ (st_k.M_dual t) (st_next.G_var t) st_next.C)

/-- Concrete one-step execution of Algorithm 1 (`arXiv:2508.03049`, Section 3.4 & Eq. (20)),
mapping `st_k` to `st_{k+1}` via Sylvester `C`-update, canonical `ltnnGlobalProxUpdate`
`H_t`-update, Helmholtz `G_t`-update (`gSplitSubproblemUpdate`), and multiplier updates
`V_t, M_t`. -/
noncomputable def admmStep (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (G : PatchClustering W H L N q)
    (α : Fin 3 → ℝ) (ε : ℝ) {μ : ℝ} (hμ : 0 < μ) [NeZero q]
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (st_k : ADMMState W H L G) :
    ADMMState W H L G :=
  let C_next := cSubproblemUpdate M R hμ X Y st_k.G_var st_k.M_dual
  let H_next : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q := fun t n ↦
    ltnnGlobalProxUpdate (α t / (2 * μ)) ε
      (modeGrad t (extractGroupTensor G (st_k.G_var t) n) - ((2 * μ)⁻¹) • st_k.V_dual t n)
  let G_next : Fin 3 → Tensor3 ℝ W H L := fun t ↦
    gSplitSubproblemUpdate G μ t C_next (st_k.M_dual t) (H_next t) (st_k.V_dual t)
  let V_next : Fin 3 → (n : Fin N) → Tensor3 ℝ (G.clusterSize n) L q := fun t n ↦
    vDualUpdate G μ (st_k.V_dual t) (fun m ↦ extractGroupTensor G (G_next t) m) (H_next t) t n
  let M_next : Fin 3 → Tensor3 ℝ W H L := fun t ↦
    mDualUpdate μ (st_k.M_dual t) (G_next t) C_next
  { C := C_next
    G_var := G_next
    H_var := H_next
    M_dual := M_next
    V_dual := V_next }

/-- Every transition `(st_k, admmStep ... st_k)` generated by `admmStep` is a valid Algorithm 1
ADMM iterate satisfying `IsADMMIterate`. -/
theorem isADMMIterate_admmStep (M : HSISRObservationModel W H S w h s)
    {R : Matrix (Fin S) (Fin L) ℝ} (hR : R.IsOrthonormalCols)
    (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (hα : ∀ t : Fin 3, 0 ≤ α t)
    {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) [NeZero q]
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (st_k : ADMMState W H L G) :
    IsADMMIterate M R G α ε μ X Y st_k (admmStep M R G α ε hμ X Y st_k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (cSubproblemUpdate_is_unique_minimizer M hR hμ X Y st_k.G_var st_k.M_dual).1
  · intro t n H_n
    exact ltnnGlobalProxUpdate_is_minimizer (hα t) hε hμ _ H_n
  · intro t G_t
    dsimp only [admmStep]
    set G_opt := gSplitSubproblemUpdate G μ t
      (cSubproblemUpdate M R hμ X Y st_k.G_var st_k.M_dual) (st_k.M_dual t)
      (fun n ↦ ltnnGlobalProxUpdate (α t / (2 * μ)) ε
        (modeGrad t (extractGroupTensor G (st_k.G_var t) n) - ((2 * μ)⁻¹) • st_k.V_dual t n))
      (st_k.V_dual t)
    have hsc := (gSplitSubproblemUpdate_is_unique_minimizer G hμ t
      (cSubproblemUpdate M R hμ X Y st_k.G_var st_k.M_dual) (st_k.M_dual t)
      (fun n ↦ ltnnGlobalProxUpdate (α t / (2 * μ)) ε
        (modeGrad t (extractGroupTensor G (st_k.G_var t) n) - ((2 * μ)⁻¹) • st_k.V_dual t n))
      (st_k.V_dual t)).2 G_t
    have hnn : 0 ≤ μ * frobNorm (G_t - G_opt) ^ 2 := by positivity
    linarith
  · intro t n; rfl
  · intro t; rfl

end HSubproblemAndGSubproblem

end Papers.arxiv_2508_03049
