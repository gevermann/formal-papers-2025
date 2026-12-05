module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalPerturbation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Papers.arxiv_2510_21772.ChainAdjoints
public import Papers.arxiv_2510_21772.Method
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Section 4: Layerwise Jacobians, Condition-Number Propagation, and ANN Backpropagation

This module formalizes Section 4 ("Why Well-Conditioned Layers Help", Proposition 5
`\label{prop:layerwise}` and Corollary 6 `\label{cor:grad}`) of Jinwoo Baek,
*Chebyshev Moment Regularization (CMR): Condition-Number Control with Moment Shaping*
(`arXiv:2510.21772v1`), in full heterogeneous-width rectangular generality and directly connected to
canonical `NeuralNetwork.ANNChain` networks:

1. **Singular-value stretch bounds, multiplicative inequalities (`\tag{$*$}`), and diagonal
   spectra** (reusing canonical `Matrix.minSingularValue_mul_norm_le` and
   `Matrix.spectralNorm_one`):
   `le_minSingularValue_iff`, `minSingularValue_one`,
   `minSingularValue_diagonal_le_abs_and_abs_le_spectralNorm_diagonal`,
   `le_minSingularValue_diagonal`, `spectralNorm_diagonal_le`,
   `minSingularValue_and_spectralNorm_diagonal_bounds`, `minSingularValue_diagonal_eq_of_mem`, and
   `spectralNorm_diagonal_eq_of_mem`.
2. **Heterogeneous feedforward chains, layerwise Jacobians, and `NeuralNetwork.ANNChain`**:
   `matrixChainProdHet`, `matrixChainProdHet_cons`, `layerJacobianChain` ($D_\ell W_\ell$),
   `layerJacobian` ($W_\ell D_\ell$), `networkJacobianChain`, `networkJacobian`,
   `annChainLayerJacobian`, `annChainJacobian`, `hasFDerivAt_annChain_realizeLayerwise`, and
   `hasFDerivAt_annChain_realize`.
3. **Proposition 5 (`\label{prop:layerwise}`, lines 177–235)**:
   Step 1 single-layer bounds (`spectralNorm_layerJacobianChain_le`,
   `minSingularValue_layerJacobianChain_ge`, `spectralNorm_layerJacobian_le`,
   `minSingularValue_layerJacobian_ge`), Step 2–3 heterogeneous network product bounds
   (`spectralNorm_networkJacobianChain_le`, `minSingularValue_networkJacobianChain_ge`,
   `pinvL2CondNumber_networkJacobianChain_le`, `pinvL2CondNumber_networkJacobian_le`), and direct
   `ANNChain` bounds (`spectralNorm_annChainJacobian_le`, `minSingularValue_annChainJacobian_ge`,
   `pinvL2CondNumber_annChainJacobian_le`, `pinvL2CondNumber_annChainJacobian_hiddenAct_le`).
4. **Corollary 6 (`\label{cor:grad}`, lines 244–274)**:
   Heterogeneous transposed suffix products (`backpropJacobianTransposeHet`), direct post-activation
   backpropagation bounds on `adjointAt`
   (`adjointAt_eq_annChainLayerJacobian_transpose_mulVec`,
   `adjointAt_eq_backpropJacobianTransposeHet_mulVec`, `norm_adjointAt_le_prod_spectralNorm`,
   `norm_adjointAt_le_prod_spectralNorm_mul`, `norm_adjointAt_le_prod_pinvL2CondNumber`), and
   direct preactivation backpropagation (`preActTailRealizeFrom`, `preActTailLossFrom`,
   `preActAdjointAt`, `hasFDerivAt_preActTailLossFrom`, `preActAdjointAt_lt`,
   `preActAdjointAt_hiddenAct_last`, `norm_preActAdjointAt_le_prod_spectralNorm`,
   `norm_preActAdjointAt_hiddenAct_le_prod_spectralNorm`, `norm_preActAdjointAt_hiddenAct_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21772

open Matrix NeuralNetwork
open scoped BigOperators InnerProductSpace Matrix

section SingularValueAlgebra

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype l] in
private theorem mul_toEuclideanLin_apply [DecidableEq m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem norm_single_one (i : n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ n)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- There exists a unit vector $v \in \mathbb{R}^n$ attaining $\|A v\|_2 = \sigma_{\min}(A)$. -/
private theorem exists_unit_norm_toEuclideanLin_eq_minSingularValue [Nonempty n]
    (A : Matrix m n ℝ) :
    ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧ ‖A.toEuclideanLin v‖ = A.minSingularValue := by
  set hG := isHermitian_gramMatrix A
  obtain ⟨i, hi⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  set v := hG.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i
  have hv_eig : (gramMatrix A).toEuclideanLin v = hG.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using hG.mulVec_eigenvectorBasis i
  have hnorm : ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply,
      gramMatrix_def]
    change (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = ((Aᵀ * A) *ᵥ v.ofLp) ⬝ᵥ v.ofLp
    rw [← mulVec_mulVec, dotProduct_comm _ v.ofLp]
    conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]
  refine ⟨v, hv_norm, (sq_eq_sq₀ (norm_nonneg _) (Matrix.minSingularValue_nonneg A)).mp ?_⟩
  rw [hnorm, hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
    mul_one, hi, ← gramMinEigenvalue_def, minSingularValue_sq_eq_gramMinEigenvalue]

/-- Variational characterization of $c \le \sigma_{\min}(A)$. -/
theorem le_minSingularValue_iff [Nonempty n] {A : Matrix m n ℝ} {c : ℝ} :
    c ≤ A.minSingularValue ↔ ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine ⟨fun h x ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans
    (Matrix.minSingularValue_mul_norm_le A x), fun h ↦ ?_⟩
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_norm_toEuclideanLin_eq_minSingularValue A
  have hv := h v
  rwa [hv_norm, mul_one, hv_eq] at hv

/-- Supermultiplicativity of the smallest singular value (`\tag{$*$}`, line 196):
$\sigma_{\min}(A) \sigma_{\min}(B) \le \sigma_{\min}(A B)$. -/
private theorem minSingularValue_mul_ge [DecidableEq m] [Nonempty n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    A.minSingularValue * B.minSingularValue ≤ (A * B).minSingularValue := by
  rw [le_minSingularValue_iff]; intro x; rw [mul_toEuclideanLin_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Matrix.minSingularValue_mul_norm_le B x)
    (Matrix.minSingularValue_nonneg A)).trans
    (Matrix.minSingularValue_mul_norm_le A (B.toEuclideanLin x))

theorem minSingularValue_one [Nonempty n] : (1 : Matrix n n ℝ).minSingularValue = 1 := by
  have h1 : ∀ x : EuclideanSpace ℝ n, (1 : Matrix n n ℝ).toEuclideanLin x = x := fun x ↦ by
    ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  refine le_antisymm ?_ (le_minSingularValue_iff.mpr fun x ↦ by rw [h1 x, one_mul])
  obtain ⟨i⟩ := ‹Nonempty n›
  set e : EuclideanSpace ℝ n := EuclideanSpace.single i (1 : ℝ)
  have hle := Matrix.minSingularValue_mul_norm_le (1 : Matrix n n ℝ) e
  rwa [h1 e, norm_single_one i, mul_one] at hle

private theorem norm_diagonal_toEuclideanLin_sq (d : n → ℝ) (x : EuclideanSpace ℝ n) :
    ‖(diagonal d).toEuclideanLin x‖ ^ 2 = ∑ i : n, d i ^ 2 * x.ofLp i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖((diagonal d) *ᵥ x.ofLp) i‖ ^ 2 = _
  rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Every diagonal entry $d_i$ of $\mathrm{diag}(d)$ satisfies
$\sigma_{\min}(\mathrm{diag}(d)) \le |d_i| \le \|\mathrm{diag}(d)\|_2$. -/
theorem minSingularValue_diagonal_le_abs_and_abs_le_spectralNorm_diagonal
    (d : n → ℝ) (i : n) :
    (diagonal d).minSingularValue ≤ |d i| ∧ |d i| ≤ (diagonal d).spectralNorm := by
  set e : EuclideanSpace ℝ n := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_one i
  have hde : ‖(diagonal d).toEuclideanLin e‖ = |d i| := by
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [norm_diagonal_toEuclideanLin_sq,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [e, hj])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [e, sq_abs]
  have hmin := Matrix.minSingularValue_mul_norm_le (diagonal d) e
  have hmax := Matrix.norm_toEuclideanLin_le_spectralNorm (diagonal d) e
  rw [he, mul_one, hde] at hmin hmax
  exact ⟨hmin, hmax⟩

/-- For a diagonal matrix $\mathrm{diag}(d)$, if $0 \le \mu \le |d_i|$ for all $i$, then
$\mu \le \sigma_{\min}(\mathrm{diag}(d))$ (Section 4, Proposition 5 Step 1, line 212). -/
theorem le_minSingularValue_diagonal [Nonempty n] {d : n → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hd : ∀ i : n, μ ≤ |d i|) :
    μ ≤ (diagonal d).minSingularValue := by
  rw [le_minSingularValue_iff]; intro x
  refine (sq_le_sq₀ (mul_nonneg hμ (norm_nonneg x)) (norm_nonneg _)).mp ?_
  rw [norm_diagonal_toEuclideanLin_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : μ ^ 2 ≤ d i ^ 2 := by rw [← sq_abs (d i)]; exact pow_le_pow_left₀ hμ (hd i) 2
  rw [Real.norm_eq_abs, sq_abs]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- For a diagonal matrix $\mathrm{diag}(d)$, if $|d_i| \le L$ for all $i$ with $0 \le L$, then
$\|\mathrm{diag}(d)\|_2 \le L$ (Section 4, Proposition 5 Step 1, line 202). -/
theorem spectralNorm_diagonal_le {d : n → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hd : ∀ i : n, |d i| ≤ L) :
    (diagonal d).spectralNorm ≤ L := by
  rw [Matrix.spectralNorm_le_iff hL]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg x))).mp ?_
  rw [norm_diagonal_toEuclideanLin_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : d i ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs (d i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  rw [Real.norm_eq_abs, sq_abs]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Combined diagonal singular-value bounds: if $0 \le \mu \le |d_i| \le L$ for all $i$, then
$\mu \le \sigma_{\min}(\mathrm{diag}(d))$ and $\|\mathrm{diag}(d)\|_2 \le L$. -/
theorem minSingularValue_and_spectralNorm_diagonal_bounds [Nonempty n] {d : n → ℝ} {μ L : ℝ}
    (hμ : 0 ≤ μ) (hlow : ∀ i : n, μ ≤ |d i|) (hhigh : ∀ i : n, |d i| ≤ L) :
    μ ≤ (diagonal d).minSingularValue ∧ (diagonal d).spectralNorm ≤ L := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨le_minSingularValue_diagonal hμ hlow,
    spectralNorm_diagonal_le ((hμ.trans (hlow i₀)).trans (hhigh i₀)) hhigh⟩

/-- Exact value of $\sigma_{\min}(\mathrm{diag}(d))$ when $\mu \ge 0$ is attained at some
coordinate $i$. -/
theorem minSingularValue_diagonal_eq_of_mem [Nonempty n] {d : n → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hlow : ∀ i : n, μ ≤ |d i|) (hmem : ∃ i : n, |d i| = μ) :
    (diagonal d).minSingularValue = μ := by
  obtain ⟨i, hi⟩ := hmem
  exact le_antisymm
    ((minSingularValue_diagonal_le_abs_and_abs_le_spectralNorm_diagonal d i).1.trans_eq hi)
    (le_minSingularValue_diagonal hμ hlow)

/-- Exact value of $\|\mathrm{diag}(d)\|_2$ when $L \ge 0$ is attained at some coordinate $i$. -/
theorem spectralNorm_diagonal_eq_of_mem {d : n → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hhigh : ∀ i : n, |d i| ≤ L) (hmem : ∃ i : n, |d i| = L) :
    (diagonal d).spectralNorm = L := by
  obtain ⟨i, hi⟩ := hmem
  exact le_antisymm
    (spectralNorm_diagonal_le hL hhigh)
    (hi.symm.trans_le
      (minSingularValue_diagonal_le_abs_and_abs_le_spectralNorm_diagonal d i).2)

end SingularValueAlgebra

/-! ### 2. Heterogeneous Feedforward Chains, Layerwise Jacobians, and `ANNChain` -/

section NetworkJacobian

/-- Heterogeneous ordered matrix product $J_{L-1} \cdots J_0 \in \mathbb{R}^{d_L \times d_0}$
across layers $J_\ell \in \mathbb{R}^{d_{\ell+1} \times d_\ell}$ (Section 4, line 164). -/
def matrixChainProdHet (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] :
    {L : ℕ} → ((ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) → Matrix (d L) (d 0) ℝ
  | 0, _ => 1
  | L + 1, J =>
      J ⟨L, Nat.lt_succ_self L⟩ * matrixChainProdHet d (fun i : Fin L ↦ J i.castSucc)

@[simp]
theorem matrixChainProdHet_zero (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] :
    matrixChainProdHet d (fun i : Fin 0 ↦ Fin.elim0 i) = (1 : Matrix (d 0) (d 0) ℝ) := by
  rfl

@[simp]
theorem matrixChainProdHet_succ {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (J : (ℓ : Fin (L + 1)) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) :
    matrixChainProdHet d J =
      J ⟨L, Nat.lt_succ_self L⟩ * matrixChainProdHet d (fun i : Fin L ↦ J i.castSucc) := by
  rfl

/-- Head-peeling identity for `matrixChainProdHet`: peeling layer `0` on the right yields
$(J_L \cdots J_1) J_0$. -/
theorem matrixChainProdHet_cons : ∀ {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (J : (ℓ : Fin (L + 1)) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ),
    matrixChainProdHet d J =
      matrixChainProdHet (fun k ↦ d (k + 1)) (fun i : Fin L ↦ J i.succ) *
        J ⟨0, Nat.zero_lt_succ L⟩
  | 0, d, _, _, J => by
    rw [matrixChainProdHet_succ]
    change J ⟨0, Nat.lt_succ_self 0⟩ * 1 = 1 * J ⟨0, Nat.zero_lt_succ 0⟩
    rw [Matrix.mul_one, Matrix.one_mul]
  | L + 1, d, _, _, J => by
    rw [matrixChainProdHet_succ,
      matrixChainProdHet_cons d (fun i : Fin (L + 1) ↦ J i.castSucc), ← Matrix.mul_assoc]
    rfl

/-- Heterogeneous submultiplicativity of `spectralNorm` across $J_{L-1} \cdots J_0$
(Proposition 5, Step 2, line 217). -/
theorem spectralNorm_matrixChainProdHet_le :
    ∀ {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)],
      (∀ k ≤ L, Nonempty (d k)) → ∀ (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ),
      (matrixChainProdHet d J).spectralNorm ≤ ∏ ℓ : Fin L, (J ℓ).spectralNorm
  | 0, d, _, _, hnon, _ => by
    let : Nonempty (d 0) := hnon 0 le_rfl
    change (1 : Matrix (d 0) (d 0) ℝ).spectralNorm ≤ 1
    exact Matrix.spectralNorm_one.le
  | L + 1, d, _, _, hnon, J => by
    have hlast : (J (Fin.last L)).spectralNorm =
        (J ⟨L, Nat.lt_succ_self L⟩).spectralNorm :=
      congrArg (fun x : Fin (L + 1) ↦ (J x).spectralNorm) (Fin.ext (Fin.val_last L))
    rw [matrixChainProdHet_succ, Fin.prod_univ_castSucc, hlast, mul_comm (∏ i : Fin L, _)]
    exact (Matrix.spectralNorm_mul_le (J ⟨L, Nat.lt_succ_self L⟩) _).trans
      (mul_le_mul_of_nonneg_left
        (spectralNorm_matrixChainProdHet_le d (fun k hk ↦ hnon k (hk.trans (Nat.le_succ L)))
          (fun i : Fin L ↦ J i.castSucc))
        (Matrix.spectralNorm_nonneg (J ⟨L, Nat.lt_succ_self L⟩)))

/-- Heterogeneous supermultiplicativity of `minSingularValue` across $J_{L-1} \cdots J_0$
(Proposition 5, Step 2, line 220). -/
theorem minSingularValue_matrixChainProdHet_ge :
    ∀ {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)],
      (∀ k ≤ L, Nonempty (d k)) → ∀ (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ),
      (∏ ℓ : Fin L, (J ℓ).minSingularValue) ≤ (matrixChainProdHet d J).minSingularValue
  | 0, d, _, _, hnon, _ => by
    let : Nonempty (d 0) := hnon 0 le_rfl
    change (1 : ℝ) ≤ (1 : Matrix (d 0) (d 0) ℝ).minSingularValue
    exact minSingularValue_one.ge
  | L + 1, d, _, _, hnon, J => by
    let : Nonempty (d L) := hnon L (Nat.le_succ L)
    let : Nonempty (d 0) := hnon 0 (Nat.zero_le (L + 1))
    have hlast : (J (Fin.last L)).minSingularValue =
        (J ⟨L, Nat.lt_succ_self L⟩).minSingularValue :=
      congrArg (fun x : Fin (L + 1) ↦ (J x).minSingularValue) (Fin.ext (Fin.val_last L))
    rw [matrixChainProdHet_succ, Fin.prod_univ_castSucc, hlast, mul_comm (∏ i : Fin L, _)]
    exact (mul_le_mul_of_nonneg_left
      (minSingularValue_matrixChainProdHet_ge d (fun k hk ↦ hnon k (hk.trans (Nat.le_succ L)))
        (fun i : Fin L ↦ J i.castSucc))
      (Matrix.minSingularValue_nonneg (J ⟨L, Nat.lt_succ_self L⟩))).trans
      (minSingularValue_mul_ge (J ⟨L, Nat.lt_succ_self L⟩) _)

/-- Chain-rule layerwise Jacobian factor $J_\ell(x) = D_\ell(x) W_\ell \in
\mathbb{R}^{m \times n}$ with diagonal activation derivative on the left (Section 4, line 155).
-/
def layerJacobianChain {m n : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m n ℝ) (d : m → ℝ) : Matrix m n ℝ :=
  diagonal d * W

/-- Layerwise Jacobian factor $J_\ell(x) = W_\ell D_\ell(x) \in \mathbb{R}^{m \times n}$ in the
right-multiplied convention matching preactivation propagation $W_{\ell+1} D_\ell(x)$ (Section 4,
line 159). -/
def layerJacobian {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (d : n → ℝ) : Matrix m n ℝ :=
  W * diagonal d

theorem layerJacobianChain_def {m n : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m n ℝ) (d : m → ℝ) :
    layerJacobianChain W d = diagonal d * W := by rfl

theorem layerJacobian_def {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (d : n → ℝ) :
    layerJacobian W d = W * diagonal d := by rfl

/-- Full depth-$L$ heterogeneous network Jacobian $J(x) = J_L(x) \cdots J_1(x)$ with true
chain-rule factors $J_\ell(x) = D_\ell(x) W_\ell$ (Section 4, lines 155 and 164). -/
def networkJacobianChain {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d (ℓ.1 + 1) → ℝ) :
    Matrix (d L) (d 0) ℝ :=
  matrixChainProdHet d (fun ℓ ↦ layerJacobianChain (W ℓ) (s ℓ))

/-- Full depth-$L$ heterogeneous network Jacobian $J(x) = J_L(x) \cdots J_1(x)$ with
right-multiplied factors $J_\ell(x) = W_\ell D_\ell(x)$ (Section 4, lines 159–164). -/
def networkJacobian {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d ℓ.1 → ℝ) :
    Matrix (d L) (d 0) ℝ :=
  matrixChainProdHet d (fun ℓ ↦ layerJacobian (W ℓ) (s ℓ))

theorem networkJacobianChain_def {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ)
    (s : (ℓ : Fin L) → d (ℓ.1 + 1) → ℝ) :
    networkJacobianChain d W s =
      matrixChainProdHet d (fun ℓ ↦ layerJacobianChain (W ℓ) (s ℓ)) := by rfl

theorem networkJacobian_def {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ)
    (s : (ℓ : Fin L) → d ℓ.1 → ℝ) :
    networkJacobian d W s = matrixChainProdHet d (fun ℓ ↦ layerJacobian (W ℓ) (s ℓ)) := by rfl

/-- Single-layer chain-rule Fréchet derivative of $x \mapsto \phi(W x + b)$ for general
rectangular $W \in \mathbb{R}^{m \times n}$ (Section 4, lines 150–155). -/
theorem hasFDerivAt_elementwiseAffineLayer {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (φ φ' : ℝ → ℝ) (W : Matrix m n ℝ) (b : m → ℝ)
    (z : EuclideanSpace ℝ n)
    (hφ : ∀ i : m, HasDerivAt φ (φ' ((W.toEuclideanLin z).ofLp i + b i))
      ((W.toEuclideanLin z).ofLp i + b i)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ n ↦
        WithLp.toLp 2 (fun i ↦ φ ((W.toEuclideanLin x).ofLp i + b i)))
      (diagonal (fun i ↦ φ' ((W.toEuclideanLin z).ofLp i + b i)) *
        W).toEuclideanLin.toContinuousLinearMap z := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]; intro i; rw [hasFDerivWithinAt_univ]
  set L_i : EuclideanSpace ℝ n →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : m ↦ ℝ) i).comp W.toEuclideanLin.toContinuousLinearMap
  have hLi : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ (W.toEuclideanLin x).ofLp i + b i)
      L_i z :=
    (L_i.hasFDerivAt.add_const (b i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        simp [L_i, LinearMap.coe_toContinuousLinearMap'])
  refine ((hφ i).comp_hasFDerivAt z hLi).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    LinearMap.coe_toContinuousLinearMap', toEuclideanLin, Matrix.toLpLin_apply, L_i]
  change φ' ((W *ᵥ z.ofLp) i + b i) * (W *ᵥ v.ofLp) i =
    ((diagonal (fun j ↦ φ' ((W *ᵥ z.ofLp) j + b j)) * W) *ᵥ v.ofLp) i
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- Layer-`ℓ` Jacobian matrix `D_ℓ(x) W_ℓ` of a canonical `NeuralNetwork.ANNChain` with
activation schedule `σ` at input `x`. -/
def annChainLayerJacobian {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) (ℓ : Fin c.length) :
    Matrix (Fin (c.dimAt (ℓ.1 + 1))) (Fin (c.dimAt ℓ.1)) ℝ :=
  layerJacobianChain (c.layerAt ℓ.1).weight (fun i ↦ deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i))

theorem annChainLayerJacobian_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) (ℓ : Fin c.length) :
    annChainLayerJacobian c σ x ℓ =
      layerJacobianChain (c.layerAt ℓ.1).weight
        (fun i ↦ deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i)) := by rfl

/-- Uncast network Jacobian of a canonical `ANNChain` in `Matrix (Fin (c.dimAt c.length))
(Fin (c.dimAt 0)) ℝ`. -/
def annChainJacobianRaw {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) : Matrix (Fin (c.dimAt c.length)) (Fin (c.dimAt 0)) ℝ :=
  matrixChainProdHet (fun k ↦ Fin (c.dimAt k)) (annChainLayerJacobian c σ x)

theorem annChainJacobianRaw_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) :
    annChainJacobianRaw c σ x =
      matrixChainProdHet (fun k ↦ Fin (c.dimAt k)) (annChainLayerJacobian c σ x) := by rfl

/-- Exact full-network Jacobian `J(x) = J_L(x) ⋯ J_1(x) : Matrix (Fin dL) (Fin d0) ℝ` of a
canonical `NeuralNetwork.ANNChain` with layerwise activation schedule `σ`. -/
def annChainJacobian {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) : Matrix (Fin dL) (Fin d0) ℝ :=
  Matrix.of fun i j ↦ annChainJacobianRaw c σ x (i.cast c.dimAt_length.symm) j

theorem annChainJacobian_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) :
    annChainJacobian c σ x =
      Matrix.of fun i j ↦ annChainJacobianRaw c σ x (i.cast c.dimAt_length.symm) j := by rfl

private theorem annChainLayerJacobian_apply {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (x : Fin d0 → ℝ) (ℓ : Fin c.length)
    (r : Fin (c.dimAt (ℓ.1 + 1))) (s : Fin (c.dimAt ℓ.1)) :
    annChainLayerJacobian c σ x ℓ r s =
      deriv (σ ℓ.1) (preActAt c σ x ℓ.1 r) * (c.layerAt ℓ.1).weight r s := by
  rw [annChainLayerJacobian_def, layerJacobianChain_def, Matrix.mul_apply]
  simp [Matrix.diagonal_apply]

private theorem matrixChainProdHet_ext_dims :
    ∀ {L : ℕ} (d₁ d₂ : ℕ → ℕ) (hd : ∀ k ≤ L, d₁ k = d₂ k)
      (J₁ : (ℓ : Fin L) → Matrix (Fin (d₁ (ℓ.1 + 1))) (Fin (d₁ ℓ.1)) ℝ)
      (J₂ : (ℓ : Fin L) → Matrix (Fin (d₂ (ℓ.1 + 1))) (Fin (d₂ ℓ.1)) ℝ)
      (_ : ∀ (ℓ : Fin L) (r : Fin (d₂ (ℓ.1 + 1))) (s : Fin (d₂ ℓ.1)),
        J₁ ℓ (r.cast (hd (ℓ.1 + 1) ℓ.2).symm) (s.cast (hd ℓ.1 ℓ.2.le).symm) = J₂ ℓ r s)
      (i : Fin (d₂ L)) (j : Fin (d₂ 0)),
      matrixChainProdHet (fun k ↦ Fin (d₁ k)) J₁
          (i.cast (hd L le_rfl).symm) (j.cast (hd 0 (Nat.zero_le L)).symm) =
        matrixChainProdHet (fun k ↦ Fin (d₂ k)) J₂ i j
  | 0, d₁, d₂, hd, J₁, J₂, _, i, j => by
    change (1 : Matrix (Fin (d₁ 0)) (Fin (d₁ 0)) ℝ)
        (i.cast (hd 0 le_rfl).symm) (j.cast (hd 0 (Nat.zero_le 0)).symm) =
      (1 : Matrix (Fin (d₂ 0)) (Fin (d₂ 0)) ℝ) i j
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
  | L + 1, d₁, d₂, hd, J₁, J₂, hJ, i, j => by
    rw [matrixChainProdHet_succ, matrixChainProdHet_succ]
    change ∑ k : Fin (d₁ L),
        J₁ ⟨L, Nat.lt_succ_self L⟩ (i.cast (hd (L + 1) le_rfl).symm) k *
          matrixChainProdHet (fun m ↦ Fin (d₁ m)) (fun m : Fin L ↦ J₁ m.castSucc) k
            (j.cast (hd 0 (Nat.zero_le (L + 1))).symm) =
      ∑ k : Fin (d₂ L),
        J₂ ⟨L, Nat.lt_succ_self L⟩ i k *
          matrixChainProdHet (fun m ↦ Fin (d₂ m)) (fun m : Fin L ↦ J₂ m.castSucc) k j
    refine (Fintype.sum_equiv (finCongr (hd L (Nat.le_succ L)).symm) _ _ fun k ↦ ?_).symm
    simp only [finCongr_apply]
    have hk1 := hJ ⟨L, Nat.lt_succ_self L⟩ i k
    have hk2 := matrixChainProdHet_ext_dims d₁ d₂
      (fun m hm ↦ hd m (hm.trans (Nat.le_succ L)))
      (fun m : Fin L ↦ J₁ m.castSucc) (fun m : Fin L ↦ J₂ m.castSucc)
      (fun m r s ↦ hJ m.castSucc r s) k j
    rw [hk1, hk2]

private theorem matrixChainProdHet_cast {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (d₁ d₂ : ℕ → ℕ) (hd : ∀ k ≤ L₂, d₁ k = d₂ k)
    (J₁ : (ℓ : Fin L₁) → Matrix (Fin (d₁ (ℓ.1 + 1))) (Fin (d₁ ℓ.1)) ℝ)
    (J₂ : (ℓ : Fin L₂) → Matrix (Fin (d₂ (ℓ.1 + 1))) (Fin (d₂ ℓ.1)) ℝ)
    (hJ : ∀ (ℓ : Fin L₂) (r : Fin (d₂ (ℓ.1 + 1))) (s : Fin (d₂ ℓ.1)),
      J₁ ⟨ℓ.1, hL ▸ ℓ.2⟩ (r.cast (hd (ℓ.1 + 1) ℓ.2).symm) (s.cast (hd ℓ.1 ℓ.2.le).symm) =
        J₂ ℓ r s)
    (i : Fin (d₂ L₂)) (j : Fin (d₂ 0)) :
    matrixChainProdHet (fun k ↦ Fin (d₁ k)) J₁
        (i.cast ((congrArg d₁ hL).trans (hd L₂ le_rfl)).symm)
        (j.cast (hd 0 (Nat.zero_le L₂)).symm) =
      matrixChainProdHet (fun k ↦ Fin (d₂ k)) J₂ i j := by
  subst hL
  exact matrixChainProdHet_ext_dims d₁ d₂ hd J₁ J₂ hJ i j

private theorem matrixChainProdHet_eq_of_len_one {L : ℕ} (hL : L = 1)
    (d : ℕ → ℕ) (J : (ℓ : Fin L) → Matrix (Fin (d (ℓ.1 + 1))) (Fin (d ℓ.1)) ℝ)
    (i : Fin (d L)) (j : Fin (d 0)) :
    matrixChainProdHet (fun k ↦ Fin (d k)) J i j =
      J ⟨0, hL ▸ Nat.zero_lt_one⟩ (i.cast (congrArg d hL)) j := by
  subst hL
  rw [matrixChainProdHet_succ]
  have h0 : matrixChainProdHet (fun k ↦ Fin (d k)) (fun i : Fin 0 ↦ J i.castSucc) = 1 := rfl
  rw [h0, Matrix.mul_one]
  rfl

private theorem annChainLayerJacobian_cons_zero {d0 dk dL : ℕ} (head : AffineLayer d0 dk)
    (tail : ANNChain dk dL) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ)
    (ℓ : Fin (ANNChain.cons head tail).length) (hℓ : ℓ.1 = 0)
    (r : Fin ((ANNChain.cons head tail).dimAt (ℓ.1 + 1)))
    (s : Fin ((ANNChain.cons head tail).dimAt ℓ.1)) :
    annChainLayerJacobian (ANNChain.cons head tail) σ x ℓ r s =
      deriv (σ 0) (head.eval x (r.cast (hℓ ▸ (ANNChain.dimAt_cons_succ head tail 0)))) *
        head.weight (r.cast (hℓ ▸ (ANNChain.dimAt_cons_succ head tail 0)))
          (s.cast (hℓ ▸ (ANNChain.dimAt_zero _))) := by
  rw [annChainLayerJacobian_apply]
  obtain ⟨k, hk⟩ := ℓ
  change k = 0 at hℓ
  subst hℓ
  simp only [preActAt_def, ANNChain.layerAt_cons_zero, postActAt_zero]
  rfl

private theorem annChainLayerJacobian_cons_succ {d0 dk dL : ℕ} (head : AffineLayer d0 dk)
    (tail : ANNChain dk dL) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ)
    (ℓ : Fin (ANNChain.cons head tail).length) (m : Fin tail.length) (hℓ : ℓ.1 = m.1 + 1)
    (r : Fin ((ANNChain.cons head tail).dimAt (ℓ.1 + 1)))
    (s : Fin ((ANNChain.cons head tail).dimAt ℓ.1)) :
    annChainLayerJacobian (ANNChain.cons head tail) σ x ℓ r s =
      annChainLayerJacobian tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) m
        (r.cast ((congrArg (ANNChain.cons head tail).dimAt (congrArg (· + 1) hℓ)).trans
          (ANNChain.dimAt_cons_succ head tail (m.1 + 1))))
        (s.cast ((congrArg (ANNChain.cons head tail).dimAt hℓ).trans
          (ANNChain.dimAt_cons_succ head tail m.1))) := by
  rw [annChainLayerJacobian_apply, annChainLayerJacobian_apply]
  obtain ⟨k, hk⟩ := ℓ
  change k = m.1 + 1 at hℓ
  subst hℓ
  simp only [preActAt_cons_succ, ANNChain.layerAt_cons_succ]
  rfl

private theorem annChainJacobian_single {d0 dL : ℕ} (L : AffineLayer d0 dL)
    (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) :
    annChainJacobian (ANNChain.single L) σ x =
      layerJacobianChain L.weight (fun i ↦ deriv (σ 0) (L.eval x i)) := by
  ext i j
  rw [annChainJacobian_def, annChainJacobianRaw_def]
  change matrixChainProdHet (fun k ↦ Fin ((ANNChain.single L).dimAt k))
      (annChainLayerJacobian (ANNChain.single L) σ x)
      (i.cast (ANNChain.single L).dimAt_length.symm)
      (j.cast (ANNChain.single L).dimAt_zero.symm) = _
  rw [matrixChainProdHet_eq_of_len_one (ANNChain.length_single L), annChainLayerJacobian_apply]
  simp only [preActAt_single_zero, ANNChain.layerAt_single_zero]
  rw [layerJacobianChain_def, Matrix.mul_apply,
    Finset.sum_eq_single i
      (fun k _ hk ↦ by rw [Matrix.diagonal_apply, ite_eq_right hk.symm, zero_mul])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), Matrix.diagonal_apply_eq]
  rfl

private theorem annChainJacobian_cons {d0 dk dL : ℕ} (head : AffineLayer d0 dk)
    (tail : ANNChain dk dL) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) :
    annChainJacobian (ANNChain.cons head tail) σ x =
      annChainJacobian tail (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) *
        layerJacobianChain head.weight (fun i ↦ deriv (σ 0) (head.eval x i)) := by
  let σ' : ℕ → ℝ → ℝ := fun j ↦ σ (j + 1)
  let x' : Fin dk → ℝ := multidimAct (σ 0) (head.eval x)
  let d₂ : ℕ → ℕ := fun k ↦ match k with
    | 0 => d0
    | k' + 1 => tail.dimAt k'
  have hd : ∀ k ≤ tail.length + 1, (ANNChain.cons head tail).dimAt k = d₂ k := fun k _ ↦ by
    cases k with
    | zero => exact ANNChain.dimAt_zero _
    | succ k' => exact ANNChain.dimAt_cons_succ head tail k'
  let J₂ : (ℓ : Fin (tail.length + 1)) → Matrix (Fin (d₂ (ℓ.1 + 1))) (Fin (d₂ ℓ.1)) ℝ :=
    fun ℓ ↦ Matrix.of fun r s ↦
      annChainLayerJacobian (ANNChain.cons head tail) σ x
        ⟨ℓ.1, (ANNChain.length_cons head tail).symm ▸ ℓ.2⟩
        (r.cast (hd (ℓ.1 + 1) ℓ.2).symm) (s.cast (hd ℓ.1 ℓ.2.le).symm)
  ext i j
  rw [annChainJacobian_def, annChainJacobianRaw_def]
  change matrixChainProdHet (fun k ↦ Fin ((ANNChain.cons head tail).dimAt k))
      (annChainLayerJacobian (ANNChain.cons head tail) σ x)
      ((i.cast tail.dimAt_length.symm).cast
        ((congrArg (ANNChain.cons head tail).dimAt (ANNChain.length_cons head tail)).trans
          (hd (tail.length + 1) le_rfl)).symm)
      (j.cast (hd 0 (Nat.zero_le (tail.length + 1))).symm) = _
  rw [matrixChainProdHet_cast (ANNChain.length_cons head tail) (ANNChain.cons head tail).dimAt d₂
    hd (annChainLayerJacobian (ANNChain.cons head tail) σ x) J₂ (fun _ _ _ ↦ rfl)]
  rw [matrixChainProdHet_cons (fun k ↦ Fin (d₂ k)) J₂]
  change (matrixChainProdHet (fun k ↦ Fin (tail.dimAt k)) (fun m : Fin tail.length ↦ J₂ m.succ) *
      J₂ ⟨0, Nat.zero_lt_succ tail.length⟩) (i.cast tail.dimAt_length.symm) j = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (finCongr tail.dimAt_zero) _ _ fun k ↦ ?_
  have htail_entry : matrixChainProdHet (fun k ↦ Fin (tail.dimAt k))
      (fun m : Fin tail.length ↦ J₂ m.succ) (i.cast tail.dimAt_length.symm) k =
      annChainJacobianRaw tail σ' x' (i.cast tail.dimAt_length.symm) k := by
    refine matrixChainProdHet_ext_dims tail.dimAt tail.dimAt (fun _ _ ↦ rfl)
      (fun m : Fin tail.length ↦ J₂ m.succ) (annChainLayerJacobian tail σ' x')
      (fun m r s ↦ ?_) (i.cast tail.dimAt_length.symm) k
    exact annChainLayerJacobian_cons_succ head tail σ x
      ⟨m.succ.1, (ANNChain.length_cons head tail).symm ▸ m.succ.2⟩ m (Fin.val_succ m) _ _
  have hhead_entry : J₂ ⟨0, Nat.zero_lt_succ tail.length⟩ k j =
      layerJacobianChain head.weight (fun r ↦ deriv (σ 0) (head.eval x r))
        (k.cast tail.dimAt_zero) j := by
    have h0 := annChainLayerJacobian_cons_zero head tail σ x
      ⟨0, (ANNChain.length_cons head tail).symm ▸ Nat.zero_lt_succ tail.length⟩ rfl
      ((k.cast tail.dimAt_zero).cast (ANNChain.dimAt_cons_succ head tail 0).symm)
      (j.cast (ANNChain.dimAt_zero _).symm)
    rw [layerJacobianChain_def, Matrix.mul_apply,
      Finset.sum_eq_single (k.cast tail.dimAt_zero)
        (fun a _ ha ↦ by rw [Matrix.diagonal_apply, ite_eq_right ha.symm, zero_mul])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim), Matrix.diagonal_apply_eq]
    exact h0
  rw [htail_entry, hhead_entry, annChainJacobian_def, annChainJacobianRaw_def, finCongr_apply]
  rfl

private theorem toEuclideanLin_toCLM_comp (l m n : ℕ)
    (B : Matrix (Fin l) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    B.toEuclideanLin.toContinuousLinearMap.comp A.toEuclideanLin.toContinuousLinearMap =
      (B * A).toEuclideanLin.toContinuousLinearMap := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  change (B.toEuclideanLin (A.toEuclideanLin v)).ofLp i = ((B * A).toEuclideanLin v).ofLp i
  rw [mul_toEuclideanLin_apply]

/-- **Exact Network Jacobian Chain Rule**: for any `c : ANNChain d0 dL` differentiable at all
forward preactivations `preActAt c σ x.ofLp l i`, the Fréchet derivative of `realizeLayerwise c σ`
at `x : EuclideanSpace ℝ (Fin d0)` is `annChainJacobian c σ x.ofLp`. -/
theorem hasFDerivAt_annChain_realizeLayerwise : ∀ {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d0)),
    (∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (preActAt c σ x.ofLp l i)) →
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d0) ↦
        WithLp.toLp 2 (realizeLayerwise c σ u.ofLp))
      (annChainJacobian c σ x.ofLp).toEuclideanLin.toContinuousLinearMap x
  | _, _, ANNChain.single L, σ, x, hσ => by
    rw [annChainJacobian_single]
    have h0 : ∀ i : Fin _, HasDerivAt (σ 0) (deriv (σ 0) (L.eval x.ofLp i)) (L.eval x.ofLp i) :=
      fun i ↦ by simpa only [preActAt_single_zero] using (hσ 0 (ANNChain.length_pos _) i).hasDerivAt
    have hlay := hasFDerivAt_elementwiseAffineLayer (σ 0) (deriv (σ 0)) L.weight L.bias x
      (fun i ↦ by
        simpa only [AffineLayer.eval_apply, toEuclideanLin, Matrix.toLpLin_apply] using h0 i)
    refine (hlay.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      ext i; simp [AffineLayer.eval_apply])).congr_fderiv ?_
    ext v i
    simp [layerJacobianChain_def, AffineLayer.eval_apply, toEuclideanLin, Matrix.toLpLin_apply,
      LinearMap.coe_toContinuousLinearMap']
  | _, _, ANNChain.cons head tail, σ, x, hσ => by
    let σ' : ℕ → ℝ → ℝ := fun j ↦ σ (j + 1)
    let x' : EuclideanSpace ℝ _ := WithLp.toLp 2 (multidimAct (σ 0) (head.eval x.ofLp))
    have hσ0 : ∀ i : Fin _,
        HasDerivAt (σ 0) (deriv (σ 0) (head.eval x.ofLp i)) (head.eval x.ofLp i) := fun i ↦ by
      have h := hσ 0 (ANNChain.length_pos _) i
      rw [preActAt_def, ANNChain.layerAt_cons_zero, postActAt_zero] at h
      exact h.hasDerivAt
    have hhead_raw := hasFDerivAt_elementwiseAffineLayer (σ 0) (deriv (σ 0)) head.weight head.bias
      x (fun i ↦ by
        simpa only [AffineLayer.eval_apply, toEuclideanLin, Matrix.toLpLin_apply] using hσ0 i)
    have hhead : HasFDerivAt
        (fun u : EuclideanSpace ℝ _ ↦ WithLp.toLp 2 (multidimAct (σ 0) (head.eval u.ofLp)))
        (Matrix.toEuclideanLin
          (layerJacobianChain head.weight
            (fun i ↦ deriv (σ 0) (head.eval x.ofLp i)))).toContinuousLinearMap
        x := by
      refine (hhead_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        ext i; simp [AffineLayer.eval_apply])).congr_fderiv ?_
      ext v i
      simp [layerJacobianChain_def, AffineLayer.eval_apply, toEuclideanLin, Matrix.toLpLin_apply,
        LinearMap.coe_toContinuousLinearMap']
    have hσ' : ∀ l < tail.length, ∀ i : Fin (tail.dimAt (l + 1)),
        DifferentiableAt ℝ (σ' l) (preActAt tail σ' x'.ofLp l i) := fun l hl i ↦ by
      have hk : l + 1 < (ANNChain.cons head tail).length := by rw [ANNChain.length_cons]; omega
      simpa only [preActAt_cons_succ, x'] using hσ (l + 1) hk i
    have htail := hasFDerivAt_annChain_realizeLayerwise tail σ' x' hσ'
    have hcomp := htail.comp x hhead
    rw [toEuclideanLin_toCLM_comp, ← annChainJacobian_cons] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [realizeLayerwise_cons])

/-- For standard feedforward realization `c.realize φ` (where the final layer is affine, i.e.
`hiddenAct c φ`), the Fréchet derivative at `x` is `annChainJacobian c (hiddenAct c φ) x.ofLp`,
whose final activation diagonal factor is `1` (`D_L = I`). -/
theorem hasFDerivAt_annChain_realize {d0 dL : ℕ} (c : ANNChain d0 dL) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d0))
    (hφ : ∀ l < c.length - 1, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ φ (preActAt c (hiddenAct c φ) x.ofLp l i)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d0) ↦ WithLp.toLp 2 (c.realize φ u.ofLp))
      (annChainJacobian c (hiddenAct c φ) x.ofLp).toEuclideanLin.toContinuousLinearMap x := by
  have hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (hiddenAct c φ l) (preActAt c (hiddenAct c φ) x.ofLp l i) := by
    intro l hl i; rw [hiddenAct_def]; split_ifs with hlt
    · exact hφ l hlt i
    · exact differentiableAt_id
  simpa only [realizeLayerwise_hiddenAct] using
    hasFDerivAt_annChain_realizeLayerwise c (hiddenAct c φ) x hσ

private theorem spectralNorm_cast_rows {k k' m₀ : ℕ} (h : k = k')
    (A : Matrix (Fin k) (Fin m₀) ℝ) :
    (Matrix.of fun (i : Fin k') j ↦ A (i.cast h.symm) j).spectralNorm = A.spectralNorm := by
  subst h; rfl

private theorem minSingularValue_cast_rows {k k' m₀ : ℕ} (h : k = k')
    (A : Matrix (Fin k) (Fin m₀) ℝ) :
    (Matrix.of fun (i : Fin k') j ↦ A (i.cast h.symm) j).minSingularValue =
      A.minSingularValue := by
  subst h; rfl

private theorem pinvL2CondNumber_cast_rows {k k' m₀ : ℕ} (h : k = k')
    (A : Matrix (Fin k) (Fin m₀) ℝ) :
    (Matrix.of fun (i : Fin k') j ↦ A (i.cast h.symm) j).pinvL2CondNumber = A.pinvL2CondNumber := by
  subst h; rfl

private theorem spectralNorm_annChainJacobian_eq {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) :
    (annChainJacobian c σ x).spectralNorm = (annChainJacobianRaw c σ x).spectralNorm := by
  rw [annChainJacobian_def]
  exact spectralNorm_cast_rows c.dimAt_length (annChainJacobianRaw c σ x)

private theorem minSingularValue_annChainJacobian_eq {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) :
    (annChainJacobian c σ x).minSingularValue =
      (annChainJacobianRaw c σ x).minSingularValue := by
  rw [annChainJacobian_def]
  exact minSingularValue_cast_rows c.dimAt_length (annChainJacobianRaw c σ x)

private theorem pinvL2CondNumber_annChainJacobian_eq {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) :
    (annChainJacobian c σ x).pinvL2CondNumber =
      (annChainJacobianRaw c σ x).pinvL2CondNumber := by
  rw [annChainJacobian_def]
  exact pinvL2CondNumber_cast_rows c.dimAt_length (annChainJacobianRaw c σ x)

end NetworkJacobian

/-! ### 3. Proposition 5: Layerwise Jacobian and Condition Bounds -/

section Proposition5

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Proposition 5, Step 1 (chain-rule order, line 206)**:
For $J_\ell(x) = D_\ell(x) W_\ell$ with $|d_i| \le L_\ell$ and $L_\ell \ge 0$,
$\|J_\ell(x)\|_2 \le L_\ell \|W_\ell\|_2$. -/
theorem spectralNorm_layerJacobianChain_le
    (W : Matrix m n ℝ) {d : m → ℝ} {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i : m, |d i| ≤ L) :
    (layerJacobianChain W d).spectralNorm ≤ L * W.spectralNorm := by
  rw [layerJacobianChain_def]
  exact (Matrix.spectralNorm_mul_le (diagonal d) W).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_diagonal_le hL hd) (Matrix.spectralNorm_nonneg W))

/-- **Proposition 5, Step 1 (chain-rule order, line 211)**:
For $J_\ell(x) = D_\ell(x) W_\ell$ with $0 \le \mu_\ell \le |d_i|$ for all $i$,
$\mu_\ell \sigma_{\min}(W_\ell) \le \sigma_{\min}(J_\ell(x))$. -/
theorem minSingularValue_layerJacobianChain_ge [Nonempty m] [Nonempty n]
    (W : Matrix m n ℝ) {d : m → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i : m, μ ≤ |d i|) :
    μ * W.minSingularValue ≤ (layerJacobianChain W d).minSingularValue := by
  rw [layerJacobianChain_def]
  exact (mul_le_mul_of_nonneg_right (le_minSingularValue_diagonal hμ hd)
    (Matrix.minSingularValue_nonneg W)).trans (minSingularValue_mul_ge (diagonal d) W)

omit [DecidableEq m] in
/-- **Proposition 5, Step 1 (right-multiplied order, line 206)**:
For $J_\ell(x) = W_\ell D_\ell(x)$ with $|d_i| \le L_\ell$ and $L_\ell \ge 0$,
$\|J_\ell(x)\|_2 \le L_\ell \|W_\ell\|_2$. -/
theorem spectralNorm_layerJacobian_le
    (W : Matrix m n ℝ) {d : n → ℝ} {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i : n, |d i| ≤ L) :
    (layerJacobian W d).spectralNorm ≤ L * W.spectralNorm := by
  rw [layerJacobian_def]
  calc (W * diagonal d).spectralNorm
      ≤ W.spectralNorm * (diagonal d).spectralNorm := Matrix.spectralNorm_mul_le W (diagonal d)
    _ ≤ W.spectralNorm * L :=
        mul_le_mul_of_nonneg_left (spectralNorm_diagonal_le hL hd) (Matrix.spectralNorm_nonneg W)
    _ = L * W.spectralNorm := mul_comm _ _

omit [DecidableEq m] in
/-- **Proposition 5, Step 1 (right-multiplied order, line 211)**:
For $J_\ell(x) = W_\ell D_\ell(x)$ with $0 \le \mu_\ell \le |d_i|$ for all $i$,
$\mu_\ell \sigma_{\min}(W_\ell) \le \sigma_{\min}(J_\ell(x))$. -/
theorem minSingularValue_layerJacobian_ge [Nonempty n]
    (W : Matrix m n ℝ) {d : n → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i : n, μ ≤ |d i|) :
    μ * W.minSingularValue ≤ (layerJacobian W d).minSingularValue := by
  rw [layerJacobian_def]
  calc μ * W.minSingularValue
      = W.minSingularValue * μ := mul_comm _ _
    _ ≤ W.minSingularValue * (diagonal d).minSingularValue :=
        mul_le_mul_of_nonneg_left (le_minSingularValue_diagonal hμ hd)
          (Matrix.minSingularValue_nonneg W)
    _ ≤ (W * diagonal d).minSingularValue := minSingularValue_mul_ge W (diagonal d)

/-- **Proposition 5, Step 2 (upper bound, lines 181 & 217)** for heterogeneous
`networkJacobianChain` ($J_\ell = D_\ell W_\ell$):
$\|J(x)\|_2 \le \prod_{\ell=1}^L L_\ell \|W_\ell\|_2$. -/
theorem spectralNorm_networkJacobianChain_le {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d (ℓ.1 + 1) → ℝ)
    (Lip : Fin L → ℝ) (hLip : ∀ ℓ : Fin L, 0 ≤ Lip ℓ)
    (hs : ∀ ℓ : Fin L, ∀ i : d (ℓ.1 + 1), |s ℓ i| ≤ Lip ℓ) :
    (networkJacobianChain d W s).spectralNorm ≤ ∏ ℓ : Fin L, (Lip ℓ * (W ℓ).spectralNorm) := by
  rw [networkJacobianChain_def]
  exact (spectralNorm_matrixChainProdHet_le d hnon _).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _)
      (fun ℓ _ ↦ by
        let : Nonempty (d (ℓ.1 + 1)) := hnon (ℓ.1 + 1) ℓ.2
        let : Nonempty (d ℓ.1) := hnon ℓ.1 ℓ.2.le
        exact spectralNorm_layerJacobianChain_le (W ℓ) (hLip ℓ) (hs ℓ)))

/-- **Proposition 5, Step 2 (lower bound, line 220)** for heterogeneous `networkJacobianChain`
($J_\ell = D_\ell W_\ell$):
$\prod_{\ell=1}^L \mu_\ell \sigma_{\min}(W_\ell) \le \sigma_{\min}(J(x))$. -/
theorem minSingularValue_networkJacobianChain_ge {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d (ℓ.1 + 1) → ℝ)
    (μ : Fin L → ℝ) (hμ : ∀ ℓ : Fin L, 0 ≤ μ ℓ)
    (hs : ∀ ℓ : Fin L, ∀ i : d (ℓ.1 + 1), μ ℓ ≤ |s ℓ i|) :
    (∏ ℓ : Fin L, (μ ℓ * (W ℓ).minSingularValue)) ≤
      (networkJacobianChain d W s).minSingularValue := by
  rw [networkJacobianChain_def]
  exact (Finset.prod_le_prod₀
    (fun ℓ _ ↦ mul_nonneg (hμ ℓ) (Matrix.minSingularValue_nonneg (W ℓ)))
    (fun ℓ _ ↦ by
      let : Nonempty (d (ℓ.1 + 1)) := hnon (ℓ.1 + 1) ℓ.2
      let : Nonempty (d ℓ.1) := hnon ℓ.1 ℓ.2.le
      exact minSingularValue_layerJacobianChain_ge (W ℓ) (hμ ℓ) (hs ℓ))).trans
    (minSingularValue_matrixChainProdHet_ge d hnon _)

private theorem pinvL2CondNumber_prod_le_helper {L : ℕ} {m_in m_out : Type*}
    [Fintype m_in] [Fintype m_out] [DecidableEq m_in] [DecidableEq m_out]
    (J : Matrix m_out m_in ℝ) (W_norm W_min W_cond μ Lip : Fin L → ℝ)
    (hJ_max : J.spectralNorm ≤ ∏ ℓ : Fin L, (Lip ℓ * W_norm ℓ))
    (hJ_min : (∏ ℓ : Fin L, (μ ℓ * W_min ℓ)) ≤ J.minSingularValue)
    (hμ_pos : ∀ ℓ : Fin L, 0 < μ ℓ) (hW_pos : ∀ ℓ : Fin L, 0 < W_min ℓ)
    (hW_norm_nn : ∀ ℓ : Fin L, 0 ≤ W_norm ℓ)
    (hLip : ∀ ℓ : Fin L, 0 ≤ Lip ℓ) (hcond : ∀ ℓ : Fin L, W_cond ℓ = W_norm ℓ / W_min ℓ) :
    0 < J.minSingularValue ∧
      J.pinvL2CondNumber ≤ (∏ ℓ : Fin L, W_cond ℓ) * (∏ ℓ : Fin L, (Lip ℓ / μ ℓ)) := by
  have hprod_pos : 0 < ∏ ℓ : Fin L, (μ ℓ * W_min ℓ) :=
    Finset.prod_pos fun ℓ _ ↦ mul_pos (hμ_pos ℓ) (hW_pos ℓ)
  have hmin_pos : 0 < J.minSingularValue := hprod_pos.trans_le hJ_min
  refine ⟨hmin_pos, ?_⟩
  rw [pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin_pos]
  calc J.spectralNorm / J.minSingularValue
      ≤ (∏ ℓ : Fin L, (Lip ℓ * W_norm ℓ)) / (∏ ℓ : Fin L, (μ ℓ * W_min ℓ)) :=
        div_le_div₀ (Finset.prod_nonneg fun ℓ _ ↦ mul_nonneg (hLip ℓ) (hW_norm_nn ℓ))
          hJ_max hprod_pos hJ_min
    _ = ∏ ℓ : Fin L, ((Lip ℓ * W_norm ℓ) / (μ ℓ * W_min ℓ)) := by rw [← Finset.prod_div_distrib]
    _ = ∏ ℓ : Fin L, (W_cond ℓ * (Lip ℓ / μ ℓ)) := by
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [hcond ℓ, mul_comm (Lip ℓ), mul_comm (μ ℓ), mul_div_mul_comm]
    _ = (∏ ℓ : Fin L, W_cond ℓ) * (∏ ℓ : Fin L, (Lip ℓ / μ ℓ)) := Finset.prod_mul_distrib

/-- **Proposition 5, Step 3 (`\label{prop:layerwise}`, boxed inequality on line 185)** for
heterogeneous `networkJacobianChain` ($J_\ell = D_\ell W_\ell$), stated via
`Matrix.pinvL2CondNumber`: when $\mu_\ell > 0$ and $\sigma_{\min}(W_\ell) > 0$ for all layers
$\ell$,
$$\kappa(J(x)) \le \left(\prod_{\ell=1}^L \kappa(W_\ell)\right) \cdot
\left(\prod_{\ell=1}^L \frac{L_\ell}{\mu_\ell}\right).$$ -/
theorem pinvL2CondNumber_networkJacobianChain_le {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d (ℓ.1 + 1) → ℝ)
    (μ Lip : Fin L → ℝ) (hμ_pos : ∀ ℓ : Fin L, 0 < μ ℓ)
    (hW_pos : ∀ ℓ : Fin L, 0 < (W ℓ).minSingularValue)
    (hlow : ∀ ℓ : Fin L, ∀ i : d (ℓ.1 + 1), μ ℓ ≤ |s ℓ i|)
    (hhigh : ∀ ℓ : Fin L, ∀ i : d (ℓ.1 + 1), |s ℓ i| ≤ Lip ℓ) :
    (networkJacobianChain d W s).pinvL2CondNumber ≤
      (∏ ℓ : Fin L, (W ℓ).pinvL2CondNumber) * (∏ ℓ : Fin L, (Lip ℓ / μ ℓ)) := by
  have hLip : ∀ ℓ : Fin L, 0 ≤ Lip ℓ := fun ℓ ↦ by
    obtain ⟨i₀⟩ := hnon (ℓ.1 + 1) ℓ.2
    exact ((hμ_pos ℓ).le.trans (hlow ℓ i₀)).trans (hhigh ℓ i₀)
  exact (pinvL2CondNumber_prod_le_helper (networkJacobianChain d W s)
    (fun ℓ ↦ (W ℓ).spectralNorm) (fun ℓ ↦ (W ℓ).minSingularValue)
    (fun ℓ ↦ (W ℓ).pinvL2CondNumber) μ Lip
    (spectralNorm_networkJacobianChain_le d hnon W s Lip hLip hhigh)
    (minSingularValue_networkJacobianChain_ge d hnon W s μ (fun ℓ ↦ (hμ_pos ℓ).le) hlow)
    hμ_pos hW_pos (fun ℓ ↦ Matrix.spectralNorm_nonneg (W ℓ)) hLip
    fun ℓ ↦ pinvL2CondNumber_eq_spectralNorm_div_minSingularValue (hW_pos ℓ)).2

/-- **Proposition 5, Step 2 (upper bound)** for heterogeneous right-multiplied
`networkJacobian` ($J_\ell = W_\ell D_\ell$). -/
theorem spectralNorm_networkJacobian_le {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d ℓ.1 → ℝ)
    (Lip : Fin L → ℝ) (hLip : ∀ ℓ : Fin L, 0 ≤ Lip ℓ)
    (hs : ∀ ℓ : Fin L, ∀ i : d ℓ.1, |s ℓ i| ≤ Lip ℓ) :
    (networkJacobian d W s).spectralNorm ≤ ∏ ℓ : Fin L, (Lip ℓ * (W ℓ).spectralNorm) :=
  (spectralNorm_matrixChainProdHet_le d hnon _).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _)
      (fun ℓ _ ↦ by
        let : Nonempty (d ℓ.1) := hnon ℓ.1 ℓ.2.le
        exact spectralNorm_layerJacobian_le (W ℓ) (hLip ℓ) (hs ℓ)))

/-- **Proposition 5, Step 2 (lower bound)** for heterogeneous right-multiplied
`networkJacobian` ($J_\ell = W_\ell D_\ell$). -/
theorem minSingularValue_networkJacobian_ge {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d ℓ.1 → ℝ)
    (μ : Fin L → ℝ) (hμ : ∀ ℓ : Fin L, 0 ≤ μ ℓ)
    (hs : ∀ ℓ : Fin L, ∀ i : d ℓ.1, μ ℓ ≤ |s ℓ i|) :
    (∏ ℓ : Fin L, (μ ℓ * (W ℓ).minSingularValue)) ≤
      (networkJacobian d W s).minSingularValue :=
  (Finset.prod_le_prod₀
    (fun ℓ _ ↦ mul_nonneg (hμ ℓ) (Matrix.minSingularValue_nonneg (W ℓ)))
    (fun ℓ _ ↦ by
      let : Nonempty (d ℓ.1) := hnon ℓ.1 ℓ.2.le
      exact minSingularValue_layerJacobian_ge (W ℓ) (hμ ℓ) (hs ℓ))).trans
    (minSingularValue_matrixChainProdHet_ge d hnon _)

/-- **Proposition 5, Step 3** for heterogeneous right-multiplied
`networkJacobian` ($J_\ell = W_\ell D_\ell$), stated via `Matrix.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_networkJacobian_le {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ k ≤ L, Nonempty (d k))
    (W : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (s : (ℓ : Fin L) → d ℓ.1 → ℝ)
    (μ Lip : Fin L → ℝ) (hμ_pos : ∀ ℓ : Fin L, 0 < μ ℓ)
    (hW_pos : ∀ ℓ : Fin L, 0 < (W ℓ).minSingularValue)
    (hlow : ∀ ℓ : Fin L, ∀ i : d ℓ.1, μ ℓ ≤ |s ℓ i|)
    (hhigh : ∀ ℓ : Fin L, ∀ i : d ℓ.1, |s ℓ i| ≤ Lip ℓ) :
    (networkJacobian d W s).pinvL2CondNumber ≤
      (∏ ℓ : Fin L, (W ℓ).pinvL2CondNumber) * (∏ ℓ : Fin L, (Lip ℓ / μ ℓ)) := by
  have hLip : ∀ ℓ : Fin L, 0 ≤ Lip ℓ := fun ℓ ↦ by
    obtain ⟨i₀⟩ := hnon ℓ.1 ℓ.2.le
    exact ((hμ_pos ℓ).le.trans (hlow ℓ i₀)).trans (hhigh ℓ i₀)
  exact (pinvL2CondNumber_prod_le_helper (networkJacobian d W s)
    (fun ℓ ↦ (W ℓ).spectralNorm) (fun ℓ ↦ (W ℓ).minSingularValue)
    (fun ℓ ↦ (W ℓ).pinvL2CondNumber) μ Lip
    (spectralNorm_networkJacobian_le d hnon W s Lip hLip hhigh)
    (minSingularValue_networkJacobian_ge d hnon W s μ (fun ℓ ↦ (hμ_pos ℓ).le) hlow)
    hμ_pos hW_pos (fun ℓ ↦ Matrix.spectralNorm_nonneg (W ℓ)) hLip
    fun ℓ ↦ pinvL2CondNumber_eq_spectralNorm_div_minSingularValue (hW_pos ℓ)).2

/-- **Proposition 5 for `NeuralNetwork.ANNChain` (`\label{prop:layerwise}`, upper bound)**:
spectral norm bound directly on the true Fréchet Jacobian `annChainJacobian c σ x`. -/
theorem spectralNorm_annChainJacobian_le {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) (Lip : Fin c.length → ℝ)
    (hLip : ∀ ℓ : Fin c.length, 0 ≤ Lip ℓ)
    (hd : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      |deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i)| ≤ Lip ℓ) :
    (annChainJacobian c σ x).spectralNorm ≤
      ∏ ℓ : Fin c.length, (Lip ℓ * (c.layerAt ℓ.1).weight.spectralNorm) := by
  have hnon : ∀ k ≤ c.length, Nonempty (Fin (c.dimAt k)) :=
    fun k hk ↦ Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos k hk)
  rw [spectralNorm_annChainJacobian_eq]
  exact spectralNorm_networkJacobianChain_le (fun k ↦ Fin (c.dimAt k)) hnon
    (fun ℓ ↦ (c.layerAt ℓ.1).weight) (fun ℓ i ↦ deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i))
    Lip hLip hd

/-- **Proposition 5 for `NeuralNetwork.ANNChain` (`\label{prop:layerwise}`, lower bound)**:
minimum singular-value lower bound directly on `annChainJacobian c σ x`. -/
theorem minSingularValue_annChainJacobian_ge {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) (μ : Fin c.length → ℝ)
    (hμ : ∀ ℓ : Fin c.length, 0 ≤ μ ℓ)
    (hd : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      μ ℓ ≤ |deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i)|) :
    (∏ ℓ : Fin c.length, (μ ℓ * (c.layerAt ℓ.1).weight.minSingularValue)) ≤
      (annChainJacobian c σ x).minSingularValue := by
  have hnon : ∀ k ≤ c.length, Nonempty (Fin (c.dimAt k)) :=
    fun k hk ↦ Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos k hk)
  rw [minSingularValue_annChainJacobian_eq]
  exact minSingularValue_networkJacobianChain_ge (fun k ↦ Fin (c.dimAt k)) hnon
    (fun ℓ ↦ (c.layerAt ℓ.1).weight) (fun ℓ i ↦ deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i))
    μ hμ hd

/-- **Proposition 5 for `NeuralNetwork.ANNChain` (`\label{prop:layerwise}`, boxed inequality)**
via `Matrix.pinvL2CondNumber`:
$$\kappa(J(x)) \le \left(\prod_{\ell=1}^L \kappa(W_\ell)\right) \cdot
\left(\prod_{\ell=1}^L \frac{L_\ell}{\mu_\ell}\right)$$
for the actual Fréchet derivative `annChainJacobian c σ x` of `realizeLayerwise c σ`. -/
theorem pinvL2CondNumber_annChainJacobian_le {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (x : Fin d0 → ℝ) (μ Lip : Fin c.length → ℝ)
    (hμ_pos : ∀ ℓ : Fin c.length, 0 < μ ℓ)
    (hW_pos : ∀ ℓ : Fin c.length, 0 < (c.layerAt ℓ.1).weight.minSingularValue)
    (hlow : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      μ ℓ ≤ |deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i)|)
    (hhigh : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      |deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i)| ≤ Lip ℓ) :
    (annChainJacobian c σ x).pinvL2CondNumber ≤
      (∏ ℓ : Fin c.length, (c.layerAt ℓ.1).weight.pinvL2CondNumber) *
        (∏ ℓ : Fin c.length, (Lip ℓ / μ ℓ)) := by
  have hnon : ∀ k ≤ c.length, Nonempty (Fin (c.dimAt k)) :=
    fun k hk ↦ Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos k hk)
  rw [pinvL2CondNumber_annChainJacobian_eq]
  exact pinvL2CondNumber_networkJacobianChain_le (fun k ↦ Fin (c.dimAt k)) hnon
    (fun ℓ ↦ (c.layerAt ℓ.1).weight) (fun ℓ i ↦ deriv (σ ℓ.1) (preActAt c σ x ℓ.1 i))
    μ Lip hμ_pos hW_pos hlow hhigh

/-- Specialization of Proposition 5 to `c.realize φ` (`hiddenAct c φ`), where the final affine
output layer contributes $L_L = \mu_L = 1$ and hidden layers satisfy $\mu_\ell \le |\phi'(h_\ell)|
\le L_\ell$. -/
theorem pinvL2CondNumber_annChainJacobian_hiddenAct_le {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (φ : ℝ → ℝ) (x : Fin d0 → ℝ) (μ Lip : Fin c.length → ℝ)
    (hμ_pos : ∀ ℓ : Fin c.length, ℓ.1 < c.length - 1 → 0 < μ ℓ)
    (hW_pos : ∀ ℓ : Fin c.length, 0 < (c.layerAt ℓ.1).weight.minSingularValue)
    (hlow : ∀ ℓ : Fin c.length, ℓ.1 < c.length - 1 → ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      μ ℓ ≤ |deriv φ (preActAt c (hiddenAct c φ) x ℓ.1 i)|)
    (hhigh : ∀ ℓ : Fin c.length, ℓ.1 < c.length - 1 → ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      |deriv φ (preActAt c (hiddenAct c φ) x ℓ.1 i)| ≤ Lip ℓ) :
    (annChainJacobian c (hiddenAct c φ) x).pinvL2CondNumber ≤
      (∏ ℓ : Fin c.length, (c.layerAt ℓ.1).weight.pinvL2CondNumber) *
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin c.length ↦ ℓ.1 < c.length - 1),
          (Lip ℓ / μ ℓ)) := by
  let μ' : Fin c.length → ℝ := fun ℓ ↦ if ℓ.1 < c.length - 1 then μ ℓ else 1
  let Lip' : Fin c.length → ℝ := fun ℓ ↦ if ℓ.1 < c.length - 1 then Lip ℓ else 1
  have hμ'_pos : ∀ ℓ : Fin c.length, 0 < μ' ℓ := fun ℓ ↦ by
    dsimp [μ']; split_ifs with hlt
    · exact hμ_pos ℓ hlt
    · exact zero_lt_one
  have hlow' : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      μ' ℓ ≤ |deriv (hiddenAct c φ ℓ.1) (preActAt c (hiddenAct c φ) x ℓ.1 i)| := fun ℓ i ↦ by
    rw [hiddenAct_def]; dsimp [μ']; split_ifs with hlt
    · exact hlow ℓ hlt i
    · simp
  have hhigh' : ∀ ℓ : Fin c.length, ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      |deriv (hiddenAct c φ ℓ.1) (preActAt c (hiddenAct c φ) x ℓ.1 i)| ≤ Lip' ℓ := fun ℓ i ↦ by
    rw [hiddenAct_def]; dsimp [Lip']; split_ifs with hlt
    · exact hhigh ℓ hlt i
    · simp
  have hbound := pinvL2CondNumber_annChainJacobian_le c hpos (hiddenAct c φ) x μ' Lip'
    hμ'_pos hW_pos hlow' hhigh'
  have hprod : (∏ ℓ : Fin c.length, (Lip' ℓ / μ' ℓ)) =
      ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin c.length ↦ ℓ.1 < c.length - 1),
        (Lip ℓ / μ ℓ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin c.length))
      (fun ℓ : Fin c.length ↦ ℓ.1 < c.length - 1)]
    have h1 : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin c.length ↦ ℓ.1 < c.length - 1),
        (Lip' ℓ / μ' ℓ)) =
        ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin c.length ↦ ℓ.1 < c.length - 1),
          (Lip ℓ / μ ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hlt : ℓ.1 < c.length - 1 := (Finset.mem_filter.mp hℓ).2
      simp [Lip', μ', hlt]
    have h2 : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin c.length ↦ ¬ ℓ.1 < c.length - 1),
        (Lip' ℓ / μ' ℓ)) = 1 := by
      refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
      have hnlt : ¬ ℓ.1 < c.length - 1 := (Finset.mem_filter.mp hℓ).2
      simp [Lip', μ', hnlt]
    rw [h1, h2, mul_one]
  rwa [hprod] at hbound

end Proposition5

/-! ### 4. Corollary 6: Backpropagated Gradient Propagation -/

section Corollary6

/-- Product of subsequent transposed layer Jacobians
$J_k(x)^{\mathsf{T}} \cdots J_{L-1}(x)^{\mathsf{T}} \in \mathbb{R}^{d_k \times d_L}$
across heterogeneous dimensions `d : ℕ → Type*` (Corollary 6, Step 1, line 261). -/
def backpropJacobianTransposeHet {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ)
    (k : ℕ) (hk : k ≤ L) : Matrix (d k) (d L) ℝ :=
  if hlt : k < L then
    (J ⟨k, hlt⟩)ᵀ * backpropJacobianTransposeHet d J (k + 1) hlt
  else
    have heq : k = L := Nat.le_antisymm hk (not_lt.mp hlt)
    heq ▸ (1 : Matrix (d L) (d L) ℝ)
termination_by L - k

theorem backpropJacobianTransposeHet_self {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) :
    backpropJacobianTransposeHet d J L le_rfl = 1 := by
  unfold backpropJacobianTransposeHet
  exact dite_eq_right (lt_irrefl L)

theorem backpropJacobianTransposeHet_lt {L : ℕ} (d : ℕ → Type*) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ)
    {k : ℕ} (hk : k < L) :
    backpropJacobianTransposeHet d J k hk.le =
      (J ⟨k, hk⟩)ᵀ * backpropJacobianTransposeHet d J (k + 1) hk := by
  conv_lhs => unfold backpropJacobianTransposeHet
  exact dite_eq_left hk

/-- **Corollary 6, Step 2 (`\label{cor:grad}`, lines 266–270)** for heterogeneous matrix chains:
$\|J_k^{\mathsf{T}} \cdots J_{L-1}^{\mathsf{T}}\|_2 \le \prod_{i \ge k} \|J_i\|_2$. -/
theorem spectralNorm_backpropJacobianTransposeHet_le {L : ℕ} (d : ℕ → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] (hnon : ∀ i ≤ L, Nonempty (d i))
    (J : (ℓ : Fin L) → Matrix (d (ℓ.1 + 1)) (d ℓ.1) ℝ) (k : ℕ) (hk : k ≤ L) :
    (backpropJacobianTransposeHet d J k hk).spectralNorm ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ k ≤ i.1), (J i).spectralNorm := by
  suffices h : ∀ r k, (hk : k ≤ L) → L - k = r →
      (backpropJacobianTransposeHet d J k hk).spectralNorm ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ k ≤ i.1), (J i).spectralNorm from
    h (L - k) k hk rfl
  intro r
  induction r with
  | zero =>
    intro k hk hr
    have heq : k = L := by omega
    subst heq
    let : Nonempty (d k) := hnon k le_rfl
    have hempty : Finset.univ.filter (fun i : Fin k ↦ k ≤ i.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact i.2
    rw [backpropJacobianTransposeHet_self, Matrix.spectralNorm_one, hempty, Finset.prod_empty]
  | succ r ih =>
    intro k hk hr
    have hlt : k < L := by omega
    let : Nonempty (d k) := hnon k hk
    let : Nonempty (d (k + 1)) := hnon (k + 1) hlt
    rw [backpropJacobianTransposeHet_lt d J hlt]
    have hmul := (Matrix.spectralNorm_mul_le (J ⟨k, hlt⟩)ᵀ
      (backpropJacobianTransposeHet d J (k + 1) hlt)).trans
      (mul_le_mul_of_nonneg_left (ih (k + 1) hlt (by omega)) (Matrix.spectralNorm_nonneg _))
    rw [Matrix.spectralNorm_transpose] at hmul
    have hfilt : Finset.univ.filter (fun i : Fin L ↦ k ≤ i.1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun i : Fin L ↦ k + 1 ≤ i.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : ⟨k, hlt⟩ ∉ Finset.univ.filter (fun i : Fin L ↦ k + 1 ≤ i.1) := by
      simp
    rwa [hfilt, Finset.prod_insert hnot]

/-- One-step post-activation backpropagation on `NeuralNetwork.ANNChain`:
`adjointAt c σ gL x l = (annChainLayerJacobian c σ x ⟨l, hl⟩)ᵀ *ᵥ adjointAt c σ gL x (l + 1)`. -/
theorem adjointAt_eq_annChainLayerJacobian_transpose_mulVec {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ)
    {l : ℕ} (hl : l < c.length) :
    adjointAt c σ gL x l =
      (annChainLayerJacobian c σ x ⟨l, hl⟩)ᵀ *ᵥ adjointAt c σ gL x (l + 1) := by
  rw [adjointAt_lt c σ gL x hl, annChainLayerJacobian_def, layerJacobianChain_def,
    Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  congr 1; ext i; rw [Matrix.mulVec_diagonal, hadamard_apply, mul_comm]

/-- Full suffix factorization of `adjointAt c` in terms of `backpropJacobianTransposeHet` on
`annChainLayerJacobian`. -/
theorem adjointAt_eq_backpropJacobianTransposeHet_mulVec {d0 dL : ℕ} (c : ANNChain d0 dL)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ)
    {k : ℕ} (hk : k ≤ c.length) :
    adjointAt c σ gL x k =
      backpropJacobianTransposeHet (fun j ↦ Fin (c.dimAt j))
        (annChainLayerJacobian c σ x) k hk *ᵥ adjointAt c σ gL x c.length := by
  suffices h : ∀ r k, (hk : k ≤ c.length) → c.length - k = r →
      adjointAt c σ gL x k =
        backpropJacobianTransposeHet (fun j ↦ Fin (c.dimAt j))
          (annChainLayerJacobian c σ x) k hk *ᵥ adjointAt c σ gL x c.length from
    h (c.length - k) k hk rfl
  intro r
  induction r with
  | zero =>
    intro k hk hr
    have heq : k = c.length := by omega
    subst heq; rw [backpropJacobianTransposeHet_self, Matrix.one_mulVec]
  | succ r ih =>
    intro k hk hr
    have hlt : k < c.length := by omega
    rw [adjointAt_eq_annChainLayerJacobian_transpose_mulVec c σ gL x hlt,
      backpropJacobianTransposeHet_lt _ _ hlt, ih (k + 1) hlt (by omega), Matrix.mulVec_mulVec]

/-- **Corollary 6 (`\label{cor:grad}`, post-activation gradient bound)**:
$$\left\|\frac{\partial \mathcal{L}}{\partial z_\ell}\right\|_2 \le
\left(\prod_{i \ge \ell} \|J_i(x)\|_2\right)
\left\|\frac{\partial \mathcal{L}}{\partial z_L}\right\|_2$$
directly for `adjointAt`. -/
theorem norm_adjointAt_le_prod_spectralNorm {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ))
    (x : Fin d0 → ℝ) {l : ℕ} (hl : l ≤ c.length) :
    ‖WithLp.toLp 2 (adjointAt c σ gL x l)‖ ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
        (annChainLayerJacobian c σ x i).spectralNorm) *
        ‖WithLp.toLp 2 (adjointAt c σ gL x c.length)‖ := by
  have hnon : ∀ i ≤ c.length, Nonempty (Fin (c.dimAt i)) :=
    fun i hi ↦ Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos i hi)
  have hfac := adjointAt_eq_backpropJacobianTransposeHet_mulVec c σ gL x hl
  have hlin : WithLp.toLp 2 (adjointAt c σ gL x l) =
      (backpropJacobianTransposeHet (fun j ↦ Fin (c.dimAt j))
        (annChainLayerJacobian c σ x) l hl).toEuclideanLin
          (WithLp.toLp 2 (adjointAt c σ gL x c.length)) := by
    ext i; exact congrFun hfac i
  rw [hlin]
  exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      (spectralNorm_backpropJacobianTransposeHet_le (fun j ↦ Fin (c.dimAt j)) hnon
        (annChainLayerJacobian c σ x) l hl)
      (norm_nonneg _))

/-- **Corollary 6, Step 3 (`\label{cor:grad}`, line 272, post-activation spectral-norm bound)**:
without requiring `0 < σ_min(W_i)`, for `c : ANNChain d0 dL` with positive dimensions,
`0 ≤ L_i`, and `|σ'_i| ≤ L_i`, the backpropagated gradient `adjointAt c σ gL x l` satisfies
$$\left\|\frac{\partial \mathcal{L}}{\partial z_\ell}\right\|_2 \le
\left(\prod_{i \ge \ell} L_i \|W_i\|_2\right)
\left\|\frac{\partial \mathcal{L}}{\partial z_L}\right\|_2.$$ -/
theorem norm_adjointAt_le_prod_spectralNorm_mul {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ))
    (x : Fin d0 → ℝ) (Lip : Fin c.length → ℝ) (hLip : ∀ i : Fin c.length, 0 ≤ Lip i)
    (hd : ∀ i : Fin c.length, ∀ j : Fin (c.dimAt (i.1 + 1)),
      |deriv (σ i.1) (preActAt c σ x i.1 j)| ≤ Lip i)
    {l : ℕ} (hl : l ≤ c.length) :
    ‖WithLp.toLp 2 (adjointAt c σ gL x l)‖ ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
        (Lip i * (c.layerAt i.1).weight.spectralNorm)) *
        ‖WithLp.toLp 2 (adjointAt c σ gL x c.length)‖ := by
  have h1 := norm_adjointAt_le_prod_spectralNorm c hpos σ gL x hl
  have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
      (annChainLayerJacobian c σ x i).spectralNorm) ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
        (Lip i * (c.layerAt i.1).weight.spectralNorm) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _) fun i _ ↦ ?_
    rw [annChainLayerJacobian_def]
    exact spectralNorm_layerJacobianChain_le (c.layerAt i.1).weight (hLip i) (hd i)
  exact h1.trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))

/-- **Corollary 6, Step 3 (`\label{cor:grad}`, post-activation condition-number bound)**:
for `c : ANNChain d0 dL` with positive dimensions, outer objective `Φ` having Fréchet gradient
`dotCLM (gL (realizeLayerwise c σ x))`, and `0 < σ_min(W_i)` with `|σ'_i| ≤ L_i`, the true
Fréchet sensitivity `adjointAt c σ gL x l` of `tailLossFrom c σ Φ l` derives its
$\prod (L_i \sigma_{\min}(W_i) \kappa(W_i))$ bound in `norm_adjointAt_le_prod_pinvL2CondNumber`
(using `Matrix.pinvL2CondNumber`) directly from the $\prod (L_i \|W_i\|_2)$ bound
`norm_adjointAt_le_prod_spectralNorm_mul`. -/
theorem norm_adjointAt_le_prod_pinvL2CondNumber {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (Φ : (Fin dL → ℝ) → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (realizeLayerwise c σ x))) (realizeLayerwise c σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (preActAt c σ x l i))
    (Lip : Fin c.length → ℝ) (hLip : ∀ i : Fin c.length, 0 ≤ Lip i)
    (hd : ∀ i : Fin c.length, ∀ j : Fin (c.dimAt (i.1 + 1)),
      |deriv (σ i.1) (preActAt c σ x i.1 j)| ≤ Lip i)
    (hW_pos : ∀ i : Fin c.length, 0 < (c.layerAt i.1).weight.minSingularValue)
    {l : ℕ} (hl : l ≤ c.length) :
    HasFDerivAt (tailLossFrom c σ Φ l) (dotCLM (adjointAt c σ gL x l))
        (postActAt c σ x l) ∧
      ‖WithLp.toLp 2 (adjointAt c σ gL x l)‖ ≤
        (∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
          (Lip i * (c.layerAt i.1).weight.minSingularValue *
            (c.layerAt i.1).weight.pinvL2CondNumber)) *
          ‖WithLp.toLp 2 (adjointAt c σ gL x c.length)‖ := by
  refine ⟨hasFDerivAt_tailLossFrom c σ Φ gL x hΦ hσ hl, ?_⟩
  have h1 := norm_adjointAt_le_prod_spectralNorm_mul c hpos σ gL x Lip hLip hd hl
  have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
      (Lip i * (c.layerAt i.1).weight.spectralNorm)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ l ≤ i.1),
        (Lip i * (c.layerAt i.1).weight.minSingularValue *
          (c.layerAt i.1).weight.pinvL2CondNumber) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, pinvL2CondNumber_eq_spectralNorm_div_minSingularValue (hW_pos i),
      mul_div_cancel₀ _ (hW_pos i).ne']
  rwa [hprod] at h1

/-- Tail realization from preactivation `h : Fin (c.dimAt (l + 1)) → ℝ` (applying `σ l`, then
the remaining layers `l + 1, ..., c.length - 1`). -/
def preActTailRealizeFrom {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ) (l : ℕ)
    (h : Fin (c.dimAt (l + 1)) → ℝ) : Fin dL → ℝ :=
  tailRealizeFrom c σ (l + 1) (multidimAct (σ l) h)

theorem preActTailRealizeFrom_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ) (l : ℕ)
    (h : Fin (c.dimAt (l + 1)) → ℝ) :
    preActTailRealizeFrom c σ l h = tailRealizeFrom c σ (l + 1) (multidimAct (σ l) h) := by
  rfl

/-- Tail loss functional as a function of preactivation `h : Fin (c.dimAt (l + 1)) → ℝ`. -/
def preActTailLossFrom {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin dL → ℝ) → ℝ) (l : ℕ) (h : Fin (c.dimAt (l + 1)) → ℝ) : ℝ :=
  Φ (preActTailRealizeFrom c σ l h)

theorem preActTailLossFrom_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin dL → ℝ) → ℝ) (l : ℕ) (h : Fin (c.dimAt (l + 1)) → ℝ) :
    preActTailLossFrom c σ Φ l h = Φ (preActTailRealizeFrom c σ l h) := by
  rfl

/-- Exact backpropagated preactivation gradient $\frac{\partial \mathcal{L}}{\partial h_{l+1}} =
\rho^{l+1} \circ \sigma'_l(z^{l+1})$ of an `ANNChain` at `preActAt c σ x l`. -/
def preActAdjointAt {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ) (l : ℕ) :
    Fin (c.dimAt (l + 1)) → ℝ :=
  hadamard (adjointAt c σ gL x (l + 1)) (fun i ↦ deriv (σ l) (preActAt c σ x l i))

theorem preActAdjointAt_def {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ) (l : ℕ) :
    preActAdjointAt c σ gL x l =
      hadamard (adjointAt c σ gL x (l + 1)) (fun i ↦ deriv (σ l) (preActAt c σ x l i)) := by
  rfl

/-- **Exact Preactivation Backpropagation Fréchet Derivative**: for every `l < c.length`,
`preActAdjointAt c σ gL x l` is the exact gradient of `preActTailLossFrom c σ Φ l` at
`preActAt c σ x l`. -/
theorem hasFDerivAt_preActTailLossFrom {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin dL → ℝ) → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (realizeLayerwise c σ x))) (realizeLayerwise c σ x))
    (hσ : ∀ k < c.length, ∀ i : Fin (c.dimAt (k + 1)),
      DifferentiableAt ℝ (σ k) (preActAt c σ x k i))
    {l : ℕ} (hl : l < c.length) :
    HasFDerivAt (preActTailLossFrom c σ Φ l) (dotCLM (preActAdjointAt c σ gL x l))
      (preActAt c σ x l) := by
  have htail := hasFDerivAt_tailLossFrom c σ Φ gL x hΦ hσ (Nat.succ_le_of_lt hl)
  rw [postActAt_succ] at htail
  have hact : HasFDerivAt (multidimAct (σ l))
      (ContinuousLinearMap.pi fun i ↦ deriv (σ l) (preActAt c σ x l i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.dimAt (l + 1)) ↦ ℝ) i)
      (preActAt c σ x l) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have h1 := (hasDerivAt_iff_hasFDerivAt.mp (hσ l hl i).hasDerivAt).comp (preActAt c σ x l)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.dimAt (l + 1)) ↦ ℝ) i).hasFDerivAt
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (σ l) (preActAt c σ x l i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.dimAt (l + 1)) ↦ ℝ) i) =
        deriv (σ l) (preActAt c σ x l i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.dimAt (l + 1)) ↦ ℝ) i := by
      ext h; simp [smul_eq_mul, mul_comm]
    rwa [hclm] at h1
  have hcomp : HasFDerivAt (tailLossFrom c σ Φ (l + 1) ∘ multidimAct (σ l))
      ((dotCLM (adjointAt c σ gL x (l + 1))).comp
        (ContinuousLinearMap.pi fun i ↦ deriv (σ l) (preActAt c σ x l i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.dimAt (l + 1)) ↦ ℝ) i))
      (preActAt c σ x l) := htail.comp (preActAt c σ x l) hact
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ by
    rw [preActTailLossFrom_def, preActTailRealizeFrom_def, Function.comp_apply,
      tailLossFrom_def])).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, preActAdjointAt_def, dotProduct,
    hadamard_apply, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- **Preactivation Backpropagation Recurrence (`W_{l+1} D_l`)**:
for `l + 1 < c.length`,
$$\frac{\partial \mathcal{L}}{\partial h_{l+1}} =
(W_{l+2} D_{l+1})^{\mathsf{T}} \frac{\partial \mathcal{L}}{\partial h_{l+2}} =
D_{l+1} W_{l+2}^{\mathsf{T}} \frac{\partial \mathcal{L}}{\partial h_{l+2}},$$
linking right-multiplied `layerJacobian` to heterogeneous preactivation backpropagation. -/
theorem preActAdjointAt_lt {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ) {l : ℕ} (hl : l + 1 < c.length) :
    preActAdjointAt c σ gL x l =
      (layerJacobian (c.layerAt (l + 1)).weight
        (fun i ↦ deriv (σ l) (preActAt c σ x l i)))ᵀ *ᵥ
          preActAdjointAt c σ gL x (l + 1) := by
  rw [preActAdjointAt_def, adjointAt_lt c σ gL x hl, layerJacobian_def,
    Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  ext i
  rw [Matrix.mulVec_diagonal, hadamard_apply, preActAdjointAt_def, mul_comm]

private theorem adjointAt_cast {d0 dL : ℕ} (c : ANNChain d0 dL) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ) {k : ℕ} (hk : k = c.length)
    (i : Fin (c.dimAt k)) :
    adjointAt c σ gL x k i =
      gL (realizeLayerwise c σ x) (i.cast ((congrArg c.dimAt hk).trans c.dimAt_length)) := by
  subst hk; rw [adjointAt_length, castVec_apply]

private theorem norm_toLp_castVec {m₀ n₀ : ℕ} (h : m₀ = n₀) (v : Fin n₀ → ℝ) :
    ‖WithLp.toLp 2 (castVec h v)‖ = ‖WithLp.toLp 2 v‖ := by
  subst h; congr 1

/-- Boundary condition of `preActAdjointAt` at the final layer under `hiddenAct c φ`
(`σ (c.length - 1) = id`): `preActAdjointAt` at `c.length - 1` equals `gL (c.realize φ x)`. -/
theorem preActAdjointAt_hiddenAct_last {d0 dL : ℕ} (c : ANNChain d0 dL) (φ : ℝ → ℝ)
    (gL : (Fin dL → ℝ) → (Fin dL → ℝ)) (x : Fin d0 → ℝ) :
    preActAdjointAt c (hiddenAct c φ) gL x (c.length - 1) =
      castVec ((congrArg c.dimAt (Nat.sub_add_cancel c.one_le_length)).trans c.dimAt_length)
        (gL (c.realize φ x)) := by
  ext i
  rw [preActAdjointAt_def, hadamard_apply, hiddenAct_last, deriv_id, mul_one,
    castVec_apply, adjointAt_cast c (hiddenAct c φ) gL x (Nat.sub_add_cancel c.one_le_length),
    realizeLayerwise_hiddenAct]

/-- **Corollary 6 (`\label{cor:grad}`, Preactivation Gradient Norm Bound)**:
$$\left\|\frac{\partial \mathcal{L}}{\partial h_{l+1}}\right\|_2 \le
\left(\prod_{i=l}^{L-2} \|W_{i+2} D_{i+1}\|_2\right)
\left\|\frac{\partial \mathcal{L}}{\partial h_L}\right\|_2,$$
correctly pairing each activation derivative $D_{i+1}$ with its succeeding weight $W_{i+2}$. -/
theorem norm_preActAdjointAt_le_prod_spectralNorm {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (σ : ℕ → ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ))
    (x : Fin d0 → ℝ) {l : ℕ} (hl : l ≤ c.length - 1) :
    ‖WithLp.toLp 2 (preActAdjointAt c σ gL x l)‖ ≤
      (∏ i ∈ Finset.Ico l (c.length - 1),
        (layerJacobian (c.layerAt (i + 1)).weight
          (fun j ↦ deriv (σ i) (preActAt c σ x i j))).spectralNorm) *
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x (c.length - 1))‖ := by
  suffices h : ∀ r l, (hl : l ≤ c.length - 1) → c.length - 1 - l = r →
      ‖WithLp.toLp 2 (preActAdjointAt c σ gL x l)‖ ≤
        (∏ i ∈ Finset.Ico l (c.length - 1),
          (layerJacobian (c.layerAt (i + 1)).weight
            (fun j ↦ deriv (σ i) (preActAt c σ x i j))).spectralNorm) *
          ‖WithLp.toLp 2 (preActAdjointAt c σ gL x (c.length - 1))‖ from
    h (c.length - 1 - l) l hl rfl
  intro r
  induction r with
  | zero =>
    intro l hl hr
    have heq : l = c.length - 1 := by omega
    subst heq; simp
  | succ r ih =>
    intro l hl hr
    have hlt : l + 1 < c.length := by omega
    have hstep : WithLp.toLp 2 (preActAdjointAt c σ gL x l) =
        (layerJacobian (c.layerAt (l + 1)).weight
          (fun i ↦ deriv (σ l) (preActAt c σ x l i)))ᵀ.toEuclideanLin
            (WithLp.toLp 2 (preActAdjointAt c σ gL x (l + 1))) := by
      ext i; exact congrFun (preActAdjointAt_lt c σ gL x hlt) i
    let : Nonempty (Fin (c.dimAt (l + 1))) :=
      Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos (l + 1) hlt.le)
    let : Nonempty (Fin (c.dimAt (l + 2))) :=
      Fin.pos_iff_nonempty.mp (c.hasPosDims_iff.mp hpos (l + 2) hlt)
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm
      (layerJacobian (c.layerAt (l + 1)).weight
        (fun i ↦ deriv (σ l) (preActAt c σ x l i)))ᵀ
      (WithLp.toLp 2 (preActAdjointAt c σ gL x (l + 1)))
    rw [← hstep, Matrix.spectralNorm_transpose] at hnorm
    have hrec := (hnorm.trans (mul_le_mul_of_nonneg_left (ih (l + 1) (by omega) (by omega))
      (Matrix.spectralNorm_nonneg _))).trans_eq (mul_assoc _ _ _).symm
    have hico : (layerJacobian (c.layerAt (l + 1)).weight
        (fun i ↦ deriv (σ l) (preActAt c σ x l i))).spectralNorm *
        (∏ i ∈ Finset.Ico (l + 1) (c.length - 1),
          (layerJacobian (c.layerAt (i + 1)).weight
            (fun j ↦ deriv (σ i) (preActAt c σ x i j))).spectralNorm) =
        ∏ i ∈ Finset.Ico l (c.length - 1),
          (layerJacobian (c.layerAt (i + 1)).weight
            (fun j ↦ deriv (σ i) (preActAt c σ x i j))).spectralNorm := by
      rw [← Finset.prod_Ico_consecutive _ (Nat.le_succ l) (by omega : l + 1 ≤ c.length - 1),
        Nat.Ico_succ_singleton, Finset.prod_singleton]
    rwa [hico] at hrec

/-- **Corollary 6, Step 3 (`\label{cor:grad}`, line 272, Preactivation Spectral-Norm Bound)**:
for standard `c.realize φ` (`hiddenAct c φ`), without requiring `0 < σ_min(W_{i+2})`, the
backpropagated preactivation gradient obeys
$$\left\|\frac{\partial \mathcal{L}}{\partial h_{l+1}}\right\|_2 \le
\left(\prod_{i=l}^{L-2} L_i \|W_{i+2}\|_2\right)
\left\|\frac{\partial \mathcal{L}}{\partial h_L}\right\|_2.$$ -/
theorem norm_preActAdjointAt_hiddenAct_le_prod_spectralNorm {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (φ : ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ))
    (x : Fin d0 → ℝ) (Lip : ℕ → ℝ) (hLip : ∀ i < c.length - 1, 0 ≤ Lip i)
    (hd : ∀ i < c.length - 1, ∀ j : Fin (c.dimAt (i + 1)),
      |deriv φ (preActAt c (hiddenAct c φ) x i j)| ≤ Lip i)
    {l : ℕ} (hl : l ≤ c.length - 1) :
    ‖WithLp.toLp 2 (preActAdjointAt c (hiddenAct c φ) gL x l)‖ ≤
      (∏ i ∈ Finset.Ico l (c.length - 1),
        (Lip i * (c.layerAt (i + 1)).weight.spectralNorm)) *
        ‖WithLp.toLp 2 (gL (c.realize φ x))‖ := by
  have h1 := norm_preActAdjointAt_le_prod_spectralNorm c hpos (hiddenAct c φ) gL x hl
  rw [preActAdjointAt_hiddenAct_last, norm_toLp_castVec] at h1
  have hprod : (∏ i ∈ Finset.Ico l (c.length - 1),
      (layerJacobian (c.layerAt (i + 1)).weight
        (fun j ↦ deriv (hiddenAct c φ i) (preActAt c (hiddenAct c φ) x i j))).spectralNorm) ≤
      ∏ i ∈ Finset.Ico l (c.length - 1),
        (Lip i * (c.layerAt (i + 1)).weight.spectralNorm) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Matrix.spectralNorm_nonneg _) fun i hi ↦ ?_
    have hi_lt : i < c.length - 1 := (Finset.mem_Ico.mp hi).2
    have hd_i : ∀ j : Fin (c.dimAt (i + 1)),
        |deriv (hiddenAct c φ i) (preActAt c (hiddenAct c φ) x i j)| ≤ Lip i := fun j ↦ by
      rw [hiddenAct_of_lt c φ hi_lt]; exact hd i hi_lt j
    exact spectralNorm_layerJacobian_le (c.layerAt (i + 1)).weight (hLip i hi_lt) hd_i
  exact h1.trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))

/-- **Corollary 6, Step 3 (`\label{cor:grad}`, Preactivation Condition-Number Bound)**:
for standard `c.realize φ` (`hiddenAct c φ`), derived from
`norm_preActAdjointAt_hiddenAct_le_prod_spectralNorm` when `0 < σ_min(W_{i+2})`, the
backpropagated preactivation gradient obeys (in terms of `Matrix.pinvL2CondNumber`)
$$\left\|\frac{\partial \mathcal{L}}{\partial h_{l+1}}\right\|_2 \le
\left(\prod_{i=l}^{L-2} L_i \sigma_{\min}(W_{i+2}) \kappa(W_{i+2})\right)
\left\|\frac{\partial \mathcal{L}}{\partial h_L}\right\|_2.$$ -/
theorem norm_preActAdjointAt_hiddenAct_le {d0 dL : ℕ} (c : ANNChain d0 dL)
    (hpos : c.HasPosDims) (φ : ℝ → ℝ) (gL : (Fin dL → ℝ) → (Fin dL → ℝ))
    (x : Fin d0 → ℝ) (Lip : ℕ → ℝ) (hLip : ∀ i < c.length - 1, 0 ≤ Lip i)
    (hd : ∀ i < c.length - 1, ∀ j : Fin (c.dimAt (i + 1)),
      |deriv φ (preActAt c (hiddenAct c φ) x i j)| ≤ Lip i)
    (hW_pos : ∀ i < c.length - 1, 0 < (c.layerAt (i + 1)).weight.minSingularValue)
    {l : ℕ} (hl : l ≤ c.length - 1) :
    ‖WithLp.toLp 2 (preActAdjointAt c (hiddenAct c φ) gL x l)‖ ≤
      (∏ i ∈ Finset.Ico l (c.length - 1),
        (Lip i * (c.layerAt (i + 1)).weight.minSingularValue *
          (c.layerAt (i + 1)).weight.pinvL2CondNumber)) *
        ‖WithLp.toLp 2 (gL (c.realize φ x))‖ := by
  have h1 := norm_preActAdjointAt_hiddenAct_le_prod_spectralNorm c hpos φ gL x Lip hLip hd hl
  have hprod : (∏ i ∈ Finset.Ico l (c.length - 1),
      (Lip i * (c.layerAt (i + 1)).weight.spectralNorm)) =
      ∏ i ∈ Finset.Ico l (c.length - 1),
        (Lip i * (c.layerAt (i + 1)).weight.minSingularValue *
          (c.layerAt (i + 1)).weight.pinvL2CondNumber) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < c.length - 1 := (Finset.mem_Ico.mp hi).2
    rw [mul_assoc, pinvL2CondNumber_eq_spectralNorm_div_minSingularValue (hW_pos i hi_lt),
      mul_div_cancel₀ _ (hW_pos i hi_lt).ne']
  rwa [hprod] at h1

end Corollary6

end Papers.arxiv_2510_21772
end
