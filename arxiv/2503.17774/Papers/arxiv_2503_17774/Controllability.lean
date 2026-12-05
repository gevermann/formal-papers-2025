module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.PolynomialControl.JurdjevicKupka
public import Papers.arxiv_2503_17774.PreliminariesHTD

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Controllability Analysis of Tensor-, TTD-, and HTD-Based HPDSs

This module formalizes the controllability theory of tensor-based homogeneous polynomial dynamical
systems (HPDSs) with linear control inputs, together with its tensor-train decomposition (TTD) and
hierarchical Tucker decomposition (HTD) rank criteria, algorithms, and complexity bounds:

1. **Polynomial control bridge and recursive Lie brackets**: exact alignment between
   `IsAlmostSymmetric`, `hpdsMultilinear`, and `hpdsDrift` from `Preliminaries.lean` and
   `Dynamics.IsInputSymmetricTensor`, `Dynamics.polyMultilinearEval`, and `Dynamics.polyHomogDrift`
   from `PaperLib.Optimization.PolynomialControl`, strong controllability
   `HpdsIsStronglyControllable`, order-degree parity (`Even (d + 1) ↔ Odd d`), and iterated
   origin Lie bracket identities.
2. **Full-tensor controllability matrix and odd-degree criterion**: iterated Kronecker matrix powers
   `kroneckerMatPow`, finite-column multilinear block matrices `multilinearBlockMat`, the explicit
   finite-column controllability matrix `controllabilityMatrixFull`, column-space identification
   with `Dynamics.polyReachableSubmoduleUpTo`, the odd-degree necessary and sufficient full-rank
   criterion `prop_4_2_controllability` (using the Jurdjevic–Kupka pillar), and unconditional
   linear (`k = 2`, `d = 1`) reduction to Kalman controllability under standard Lean axioms.
3. **Kronecker-SVD subspace invariance, TTD controllability, and complexity**: compact-SVD
   column-space invariance under multilinear evaluation, the TTD-based controllability matrix
   `controllabilityMatrixTTD` and iterative compact-SVD construction `alg3TTDControllability`,
   `cor_4_3_ttd_controllability`, and the operation-count bound
   `remark_4_4_ttd_controllability_ops`.
4. **HTD controllability and complexity**: the HTD-based controllability matrix
   `controllabilityMatrixHTD` and iterative bottom-up construction `alg4HTDControllability`,
   `cor_4_5_htd_controllability`, and the operation-count bound
   `remark_4_6_htd_controllability_ops`.
5. **Intended-domain benchmarks and even-degree sharpness**: an explicit non-symmetric yet almost
   symmetric `n = 2, k = 4` (`d = 3`) controllable HPDS benchmark verified across full, TTD, and
   HTD representations, together with an `n = 2, k = 3` (`d = 2`) even-degree sharpness witness
   where full controllability-matrix rank fails to imply strong controllability.

## Main declarations

* `Papers.arxiv_2503_17774.HpdsIsStronglyControllable`,
  `Papers.arxiv_2503_17774.isAlmostSymmetric_iff_isInputSymmetricTensor`,
  `Papers.arxiv_2503_17774.hpdsMultilinear_eq_polyMultilinearEval`,
  `Papers.arxiv_2503_17774.hpdsDrift_eq_polyHomogDrift`,
  `Papers.arxiv_2503_17774.even_order_iff_odd_degree`: HPDS polynomial-control bridges.
* `Papers.arxiv_2503_17774.kroneckerMatPow`, `Papers.arxiv_2503_17774.multilinearBlockMat`,
  `Papers.arxiv_2503_17774.controllabilityPrefixFull`,
  `Papers.arxiv_2503_17774.controllabilityMatrixFull`,
  `Papers.arxiv_2503_17774.prop_4_2_controllability`,
  `Papers.arxiv_2503_17774.prop_4_2_kalman_reduction`: full-tensor controllability criterion and
  linear Kalman reduction.
* `Papers.arxiv_2503_17774.span_hpdsMultilinear_eq_of_isUnitaryReducedSVD`,
  `Papers.arxiv_2503_17774.controllabilityMatrixTTD`,
  `Papers.arxiv_2503_17774.alg3TTDControllability`,
  `Papers.arxiv_2503_17774.cor_4_3_ttd_controllability`,
  `Papers.arxiv_2503_17774.remark_4_4_ttd_controllability_ops`: TTD controllability and
  operation-count complexity.
* `Papers.arxiv_2503_17774.controllabilityMatrixHTD`,
  `Papers.arxiv_2503_17774.alg4HTDControllability`,
  `Papers.arxiv_2503_17774.cor_4_5_htd_controllability`,
  `Papers.arxiv_2503_17774.remark_4_6_htd_controllability_ops`: HTD controllability and
  operation-count complexity.
* `Papers.arxiv_2503_17774.benchNonSymmCubicTensor`,
  `Papers.arxiv_2503_17774.benchNonSymmCubic_controllable_all_formats`,
  `Papers.arxiv_2503_17774.even_degree_full_rank_not_stronglyControllable`: benchmarks and
  even-degree sharpness.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`),
Section `\label{sec: HPDS}`, Subsection `\label{sec: controllability}` (lines 410–572):
* Definition 4.1 & Lie bracket recursion: `HpdsIsStronglyControllable`,
  `iterConstLieBracket_hpdsDrift_zero_of_lt`, `iterConstLieBracket_hpdsDrift_const_eq`.
* Proposition 4.2 & $k = 2$ Kalman reduction:
  `controllabilityMatrixFull`, `range_controllabilityMatrixFull_eq`, `prop_4_2_controllability`,
  `prop_4_2_kalman_reduction`.
* Corollary 4.3, Remark 4.4 & Algorithm 4.1:
  `span_hpdsMultilinear_eq_of_isUnitaryReducedSVD`, `controllabilityMatrixTTD`,
  `alg3TTDControllability`, `cor_4_3_ttd_controllability`, `alg3_ttd_controllability_iff`,
  `remark_4_4_ttd_controllability_ops`.
* Corollary 4.5, Remark 4.6 & Algorithm 4.2:
  `controllabilityMatrixHTD`, `alg4HTDControllability`, `cor_4_5_htd_controllability`,
  `alg4_htd_controllability_iff`, `remark_4_6_htd_controllability_ops`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17774

open PaperLib
open scoped Matrix

/-! ### 1. Bridge to `Dynamics` (`PolynomialControl`), strong controllability, and Lie brackets -/

/-- Exact equivalence between `IsAlmostSymmetric` on `(d + 1)`-th order cubical tensors and
`Dynamics.IsInputSymmetricTensor`. -/
@[grind =]
theorem isAlmostSymmetric_iff_isInputSymmetricTensor {d n : ℕ}
    {𝒜 : CubicOrderTensor (d + 1) n} :
    IsAlmostSymmetric 𝒜 ↔ Dynamics.IsInputSymmetricTensor 𝒜 :=
  Iff.rfl

/-- Exact definitional equality between `hpdsMultilinear` and `Dynamics.polyMultilinearEval`. -/
@[simp, grind =]
theorem hpdsMultilinear_eq_polyMultilinearEval {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (v : Fin d → Fin n → ℝ) :
    hpdsMultilinear 𝒜 v = Dynamics.polyMultilinearEval 𝒜 v :=
  rfl

/-- Exact definitional equality between `hpdsDrift` and `Dynamics.polyHomogDrift`. -/
@[simp, grind =]
theorem hpdsDrift_eq_polyHomogDrift {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (x : Fin n → ℝ) :
    hpdsDrift 𝒜 x = Dynamics.polyHomogDrift 𝒜 x :=
  rfl

/-- Function-level equality `hpdsDrift 𝒜 = Dynamics.polyHomogDrift 𝒜`. -/
theorem hpdsDrift_eq_polyHomogDrift_fun {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    hpdsDrift 𝒜 = Dynamics.polyHomogDrift 𝒜 :=
  rfl

/-- Strong controllability of the tensor-based HPDS with linear control input
`ẋ(t) = 𝒜 x(t)^{k-1} + B u(t)` (`k = d + 1`): every initial state `x₀` can be steered to every
target state `x₁` over every nontrivial time interval `[t₀, t₁]` (`t₀ < t₁`). -/
def HpdsIsStronglyControllable {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Dynamics.IsStronglyControllable (hpdsDrift 𝒜) B

/-- Definitional expansion of `HpdsIsStronglyControllable`. -/
theorem hpdsIsStronglyControllable_def {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    HpdsIsStronglyControllable 𝒜 B = Dynamics.IsStronglyControllable (hpdsDrift 𝒜) B :=
  rfl

/-- Explicit state-to-state trajectory steering characterization of `HpdsIsStronglyControllable`. -/
@[simp, grind =]
theorem hpdsIsStronglyControllable_iff {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    HpdsIsStronglyControllable 𝒜 B ↔
      ∀ (x₀ x₁ : Fin n → ℝ) ⦃t₀ t₁ : ℝ⦄, t₀ < t₁ →
        ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
          Dynamics.IsControlAffineTrajectoryOn (hpdsDrift 𝒜) B x u t₀ t₁ ∧
            x t₀ = x₀ ∧ x t₁ = x₁ :=
  Iff.rfl

/-- Order-degree parity bridge: for tensor order `k = d + 1` (polynomial drift degree `k - 1 = d`),
`k` is even if and only if the polynomial degree `d` is odd. -/
theorem even_order_iff_odd_degree (d : ℕ) : Even (d + 1) ↔ Odd d :=
  Nat.even_add_one.trans Nat.not_even_iff_odd

/-- Jacobian difference formula `[f, g]_x = ∇g(x) f(x) - ∇f(x) g(x)` for the flat vector-field Lie
bracket `Dynamics.lieBracketVec` on `ℝ^n`. -/
theorem hpdsLieBracket_eq {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Dynamics.lieBracketVec f g x = fderiv ℝ g x (f x) - fderiv ℝ f x (g x) :=
  rfl

/-- Origin vanishing of `j`-fold constant-field Lie brackets `[v_0, […, [v_{j-1}, 𝒜 x^d]]]_0 = 0`
for `j < d` when `𝒜` is almost symmetric. -/
theorem iterConstLieBracket_hpdsDrift_zero_of_lt {d j n : ℕ} (hj : j < d)
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (v : Fin j → Fin n → ℝ) :
    Dynamics.iterConstLieBracket v (hpdsDrift 𝒜) 0 = 0 :=
  Dynamics.iterConstLieBracket_polyHomogDrift_zero_of_lt hj h𝒜 v

/-- Exact `d`-fold constant-field Lie bracket identity
`[v_0, […, [v_{d-1}, 𝒜 x^d]]]_x = d! • (𝒜 v_0 ⋯ v_{d-1})` when `𝒜` is almost symmetric. -/
theorem iterConstLieBracket_hpdsDrift_eq_factorial_smul {d n : ℕ}
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) :
    Dynamics.iterConstLieBracket v (hpdsDrift 𝒜) x =
      (Nat.factorial d : ℝ) • hpdsMultilinear 𝒜 v :=
  Dynamics.iterConstLieBracket_polyHomogDrift_eq_factorial_smul h𝒜 v x

/-- Single-input specialization `[b, […, [b, 𝒜 x^d]]]_0 = d! • (𝒜 b^d)` at the origin. -/
theorem iterConstLieBracket_hpdsDrift_const_eq {d n : ℕ}
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜) (b : Fin n → ℝ) :
    Dynamics.iterConstLieBracket (fun _ : Fin d ↦ b) (hpdsDrift 𝒜) 0 =
      (Nat.factorial d : ℝ) • hpdsDrift 𝒜 b :=
  iterConstLieBracket_hpdsDrift_eq_factorial_smul h𝒜 (fun _ ↦ b) 0

/-! ### 2. Kronecker matrix powers, full controllability matrix, and Proposition 4.2 -/

/-- Iterated Kronecker matrix power `X^{[p]} = X ⊗ ⋯ ⊗ X` (`p` factors) of `X : Matrix (Fin n)
(Fin c) ℝ`, aligned with `kroneckerVecPow` and `kroneckerVecList`. -/
def kroneckerMatPow {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    (p : ℕ) → Matrix (Fin (n ^ p)) (Fin (c ^ p)) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | p + 1 =>
      (kroneckerMat X (kroneckerMatPow X p)).submatrix
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)))
        (finCongr ((Nat.pow_succ c p).trans (Nat.mul_comm (c ^ p) c)))

/-- Base case `X^{[0]} = [1]` for `kroneckerMatPow`. -/
@[simp, grind =]
theorem kroneckerMatPow_zero {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    kroneckerMatPow X 0 = Matrix.of fun _ _ ↦ 1 :=
  rfl

/-- Recursive step for `kroneckerMatPow`. -/
theorem kroneckerMatPow_succ {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (p : ℕ) :
    kroneckerMatPow X (p + 1) =
      (kroneckerMat X (kroneckerMatPow X p)).submatrix
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)))
        (finCongr ((Nat.pow_succ c p).trans (Nat.mul_comm (c ^ p) c))) :=
  rfl

/-- Mixed-product property `(X * Y)^{[p]} = X^{[p]} * Y^{[p]}` for iterated Kronecker matrix
powers. -/
theorem kroneckerMatPow_mul {n c s : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (Y : Matrix (Fin c) (Fin s) ℝ) (p : ℕ) :
    kroneckerMatPow (X * Y) p = kroneckerMatPow X p * kroneckerMatPow Y p := by
  induction p with
  | zero =>
    ext u v
    have hc1 : c ^ 0 = 1 := rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · change (1 : ℝ) = 1 * 1; ring
    · intro b _ hb; exact absurd (Fin.ext (by have := b.2; omega)) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ p ih =>
    simp only [kroneckerMatPow_succ, ih, ← kroneckerMat_mul, Matrix.submatrix_mul_equiv]

/-- Transpose compatibility `(X^{[p]})ᵀ = (Xᵀ)^{[p]}` for `kroneckerMatPow`. -/
@[simp, grind =]
theorem transpose_kroneckerMatPow {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (p : ℕ) :
    (kroneckerMatPow X p)ᵀ = kroneckerMatPow Xᵀ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    ext u v
    have htr := congr_fun (congr_fun (transpose_kroneckerMat X (kroneckerMatPow X p))
      (Fin.cast ((Nat.pow_succ c p).trans (Nat.mul_comm (c ^ p) c)) u))
      (Fin.cast ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)) v)
    simp only [kroneckerMatPow_succ, Matrix.transpose_apply, Matrix.submatrix_apply, finCongr_apply,
      ← ih]
    exact htr

/-- Entrywise evaluation of `kroneckerMatPow X d` at `(cubicPsiEquiv d n rIdx, cubicPsiEquiv d c
cIdx)`. -/
@[simp, grind =]
theorem kroneckerMatPow_cubicPsiEquiv {n c d : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (rIdx : Fin d → Fin n) (cIdx : Fin d → Fin c) :
    kroneckerMatPow X d (cubicPsiEquiv d n rIdx) (cubicPsiEquiv d c cIdx) =
      ∏ p : Fin d, X (rIdx p) (cIdx p) := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    have hr : rIdx = Fin.snoc (fun p : Fin d ↦ rIdx p.castSucc) (rIdx (Fin.last d)) := by
      funext q; refine Fin.lastCases (by simp) (fun p ↦ by simp) q
    have hc : cIdx = Fin.snoc (fun p : Fin d ↦ cIdx p.castSucc) (cIdx (Fin.last d)) := by
      funext q; refine Fin.lastCases (by simp) (fun p ↦ by simp) q
    conv_lhs => rw [hr, hc]
    rw [kroneckerMatPow_succ, Matrix.submatrix_apply, finCongr_apply, finCongr_apply,
      cubicPsiEquiv_snoc, cubicPsiEquiv_snoc, kroneckerMat_finMulEquiv, ih,
      Fin.prod_univ_castSucc, mul_comm]

/-- Action of `kroneckerMatPow X d` on `kroneckerVecList u` equals
`kroneckerVecList (fun p ↦ X *ᵥ u p)`. -/
theorem kroneckerMatPow_mulVec_kroneckerVecList {n c d : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (u : Fin d → Fin c → ℝ) :
    kroneckerMatPow X d *ᵥ kroneckerVecList u = kroneckerVecList (fun p ↦ X *ᵥ u p) := by
  ext row
  obtain ⟨rIdx, rfl⟩ := (cubicPsiEquiv d n).surjective row
  rw [kroneckerVecList_cubicPsiEquiv, Matrix.mulVec, dotProduct, ← (cubicPsiEquiv d c).sum_comp]
  simp only [kroneckerMatPow_cubicPsiEquiv, kroneckerVecList_cubicPsiEquiv, Matrix.mulVec,
    dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun cIdx _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Finite-column matrix formed by evaluating `eval : (Fin d → Fin n → ℝ) → Fin n → ℝ` on all
`d`-tuples of columns of `X : Matrix (Fin n) (Fin c) ℝ`, indexed via `cubicPsiEquiv d c`. -/
def multilinearBlockMat {d n c : ℕ} (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin c) ℝ) : Matrix (Fin n) (Fin (c ^ d)) ℝ :=
  Matrix.of fun i q ↦ eval (fun p r ↦ X r ((cubicPsiEquiv d c).symm q p)) i

/-- Definitional expansion of `multilinearBlockMat`. -/
theorem multilinearBlockMat_def {d n c : ℕ} (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin c) ℝ) :
    multilinearBlockMat eval X =
      Matrix.of fun i q ↦ eval (fun p r ↦ X r ((cubicPsiEquiv d c).symm q p)) i :=
  rfl

/-- Column evaluation of `multilinearBlockMat` at `cubicPsiEquiv d c cIdx`. -/
@[simp, grind =]
theorem multilinearBlockMat_col_cubicPsiEquiv {d n c : ℕ}
    (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) (X : Matrix (Fin n) (Fin c) ℝ)
    (cIdx : Fin d → Fin c) (i : Fin n) :
    multilinearBlockMat eval X i (cubicPsiEquiv d c cIdx) =
      eval (fun p r ↦ X r (cIdx p)) i := by
  simp [multilinearBlockMat]

/-- Pointwise congruence of `multilinearBlockMat` with respect to the multilinear evaluator. -/
theorem multilinearBlockMat_congr {d n c : ℕ}
    {eval₁ eval₂ : (Fin d → Fin n → ℝ) → Fin n → ℝ} (heq : ∀ v, eval₁ v = eval₂ v)
    (X : Matrix (Fin n) (Fin c) ℝ) :
    multilinearBlockMat eval₁ X = multilinearBlockMat eval₂ X := by
  ext i q
  simp [multilinearBlockMat, heq]

/-- Unfolded matrix product identity (`A_{(k)} (X ⊗ ⋯ ⊗ X)`): for `eval = hpdsMultilinear 𝒜`,
`multilinearBlockMat (hpdsMultilinear 𝒜) X` equals `lastModeMatricize 𝒜 * kroneckerMatPow X d`. -/
theorem multilinearBlockMat_hpdsMultilinear_eq_mul {d n c : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) (X : Matrix (Fin n) (Fin c) ℝ) :
    multilinearBlockMat (hpdsMultilinear 𝒜) X = lastModeMatricize 𝒜 * kroneckerMatPow X d := by
  ext i q
  obtain ⟨cIdx, rfl⟩ := (cubicPsiEquiv d c).surjective q
  rw [multilinearBlockMat_col_cubicPsiEquiv, hpdsMultilinear_apply, Matrix.mul_apply,
    ← (cubicPsiEquiv d n).sum_comp]
  refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
  rw [lastModeMatricize_cubicPsiEquiv, kroneckerMatPow_cubicPsiEquiv]

/-- Column-space identity for `multilinearBlockMat (hpdsMultilinear 𝒜) X`: its range equals the
linear span of `{𝒜 v_1 ⋯ v_d | ∀ p, v_p ∈ col(X)}`. -/
theorem range_multilinearBlockMat_hpdsMultilinear {d n c : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) (X : Matrix (Fin n) (Fin c) ℝ) :
    LinearMap.range (multilinearBlockMat (hpdsMultilinear 𝒜) X).mulVecLin =
      Submodule.span ℝ
        {w | ∃ v : Fin d → Fin n → ℝ,
          (∀ p, v p ∈ LinearMap.range X.mulVecLin) ∧ w = Dynamics.polyMultilinearEval 𝒜 v} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro y ⟨w, rfl⟩
    have hexp : multilinearBlockMat (hpdsMultilinear 𝒜) X *ᵥ w =
        ∑ q : Fin (c ^ d), w q • fun i ↦ multilinearBlockMat (hpdsMultilinear 𝒜) X i q := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hexp]
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ (w q) (Submodule.subset_span ?_)
    obtain ⟨cIdx, rfl⟩ := (cubicPsiEquiv d c).surjective q
    refine ⟨fun p r ↦ X r (cIdx p), fun p ↦ ⟨Pi.single (cIdx p) 1, ?_⟩, ?_⟩
    · ext r; simp [Matrix.mulVec_single]
    · ext i; exact multilinearBlockMat_col_cubicPsiEquiv (hpdsMultilinear 𝒜) X cIdx i
  · rintro _ ⟨v, hv, rfl⟩
    choose u hu using hv
    have hv_eq : v = fun p ↦ X *ᵥ u p := funext fun p ↦ (hu p).symm
    refine ⟨kroneckerVecList u, ?_⟩
    rw [Matrix.mulVecLin_apply, multilinearBlockMat_hpdsMultilinear_eq_mul, ← Matrix.mulVec_mulVec,
      kroneckerMatPow_mulVec_kroneckerVecList, lastModeMatricize_mulVec_kroneckerVecList,
      hpdsMultilinear_eq_polyMultilinearEval, hv_eq]

/-- Horizontal concatenation helper reindexing `Matrix.fromCols A C` from `Fin c₁ ⊕ Fin c₂` to
`Fin (c₁ + c₂)` while preserving the column space. -/
def appendColsFin {n c₁ c₂ : ℕ} (A : Matrix (Fin n) (Fin c₁) ℝ)
    (C : Matrix (Fin n) (Fin c₂) ℝ) : Matrix (Fin n) (Fin (c₁ + c₂)) ℝ :=
  (Matrix.fromCols A C).submatrix id finSumFinEquiv.symm

/-- Range of `appendColsFin A C` equals the supremum of the column spaces of `A` and `C`. -/
theorem range_appendColsFin {n c₁ c₂ : ℕ} (A : Matrix (Fin n) (Fin c₁) ℝ)
    (C : Matrix (Fin n) (Fin c₂) ℝ) :
    LinearMap.range (appendColsFin A C).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range C.mulVecLin := by
  have hsub : LinearMap.range (appendColsFin A C).mulVecLin =
      LinearMap.range (Matrix.fromCols A C).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, appendColsFin]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ finSumFinEquiv, ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨w ∘ finSumFinEquiv.symm, ?_⟩⟩
    · rw [← hu]; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      have hcomp := finSumFinEquiv.sum_comp
        (fun k : Fin (c₁ + c₂) ↦ Matrix.fromCols A C i (finSumFinEquiv.symm k) * u k)
      simpa only [Equiv.symm_apply_apply] using hcomp
    · rw [← hw]; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact finSumFinEquiv.symm.sum_comp
        (fun k : Fin c₁ ⊕ Fin c₂ ↦ Matrix.fromCols A C i k * w k)
  rw [hsub]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro y ⟨w, rfl⟩
    have hsplit : Matrix.fromCols A C *ᵥ w =
        A *ᵥ (w ∘ Sum.inl) + C *ᵥ (w ∘ Sum.inr) :=
      Matrix.fromCols_mulVec A C w
    rw [Matrix.mulVecLin_apply, hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨w ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨w ∘ Sum.inr, rfl⟩)
  · rintro y ⟨u, rfl⟩
    exact ⟨Sum.elim u 0, by simp [Matrix.fromCols_mulVec]⟩
  · rintro y ⟨v, rfl⟩
    exact ⟨Sum.elim 0 v, by simp [Matrix.fromCols_mulVec]⟩

/-- Column count of the `j`-th cumulative full-tensor controllability prefix `[M_0, …, M_j]`:
`c_0 = m` and `c_{j+1} = c_j + c_j^d`. -/
def fullControllabilityCols (d m : ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => fullControllabilityCols d m j + fullControllabilityCols d m j ^ d

/-- Cumulative full-tensor controllability prefix `[M_0, M_1, …, M_j]` for `j : ℕ`, initialized at
`M_0 = B` and augmented at step `j + 1` by `multilinearBlockMat (hpdsMultilinear 𝒜)` applied to the
columns of `[M_0, …, M_j]`. -/
def controllabilityPrefixFull {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (j : ℕ) → Matrix (Fin n) (Fin (fullControllabilityCols d m j)) ℝ
  | 0 => B
  | j + 1 =>
      appendColsFin (controllabilityPrefixFull 𝒜 B j)
        (multilinearBlockMat (hpdsMultilinear 𝒜) (controllabilityPrefixFull 𝒜 B j))

/-- Individual `j`-th block `M_j` in `R = [M_0, M_1, …, M_{n-1}]`: `M_0 = B` and
`M_{j+1} = multilinearBlockMat (hpdsMultilinear 𝒜) [M_0, …, M_j]`. -/
def controllabilityBlockFull {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (j : ℕ) → Matrix (Fin n)
      (Fin (if j = 0 then m else fullControllabilityCols d m (j - 1) ^ d)) ℝ
  | 0 => B
  | j + 1 => multilinearBlockMat (hpdsMultilinear 𝒜) (controllabilityPrefixFull 𝒜 B j)

/-- Full-tensor HPDS controllability matrix `R = [M_0, M_1, …, M_{n-1}]`. -/
def controllabilityMatrixFull {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (fullControllabilityCols d m (n - 1))) ℝ :=
  controllabilityPrefixFull 𝒜 B (n - 1)

/-- Definitional expansion of `controllabilityMatrixFull`. -/
theorem controllabilityMatrixFull_def {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    controllabilityMatrixFull 𝒜 B = controllabilityPrefixFull 𝒜 B (n - 1) :=
  rfl

/-- Exact column-space equality between `controllabilityPrefixFull 𝒜 B j` and the horizon-`j`
multilinear reachability submodule `Dynamics.polyReachableSubmoduleUpTo 𝒜 B j`. -/
theorem range_controllabilityPrefixFull_eq {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    LinearMap.range (controllabilityPrefixFull 𝒜 B j).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change LinearMap.range
      (appendColsFin (controllabilityPrefixFull 𝒜 B j)
        (multilinearBlockMat (hpdsMultilinear 𝒜) (controllabilityPrefixFull 𝒜 B j))).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1)
    rw [range_appendColsFin, range_multilinearBlockMat_hpdsMultilinear, ih,
      Dynamics.polyReachableSubmoduleUpTo_succ]

/-- Exact column-space equality between `controllabilityMatrixFull 𝒜 B` and
`Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1)`. -/
theorem range_controllabilityMatrixFull_eq {d n m : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (controllabilityMatrixFull 𝒜 B).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1) :=
  range_controllabilityPrefixFull_eq 𝒜 B (n - 1)

/-- For `d ≥ 1` (`k ≥ 2`), the column space of `controllabilityMatrixFull 𝒜 B` equals the full
infinite-horizon multilinear reachability submodule `Dynamics.polyReachableSubmodule 𝒜 B`. -/
theorem range_controllabilityMatrixFull_eq_polyReachableSubmodule {d n m : ℕ} (hd : 1 ≤ d)
    (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (controllabilityMatrixFull 𝒜 B).mulVecLin =
      Dynamics.polyReachableSubmodule 𝒜 B := by
  rw [range_controllabilityMatrixFull_eq, Dynamics.polyReachableSubmoduleUpTo_pred_eq hd]

/-- **Necessary and sufficient controllability criterion for odd-degree tensor-based HPDSs**:
for even tensor order `k = d + 1` (equivalently, odd polynomial degree `d = k - 1`) and an almost
symmetric dynamic tensor `𝒜`, the HPDS `ẋ = 𝒜 x^{k-1} + B u` is strongly controllable on `ℝ^n` if
and only if `controllabilityMatrixFull 𝒜 B` has full rank `n`. -/
theorem prop_4_2_controllability {d n m : ℕ} (hk : Even (d + 1))
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    HpdsIsStronglyControllable 𝒜 B ↔ (controllabilityMatrixFull 𝒜 B).rank = n := by
  have hd : Odd d := (even_order_iff_odd_degree d).mp hk
  rw [HpdsIsStronglyControllable, hpdsDrift_eq_polyHomogDrift_fun,
    Dynamics.isStronglyControllable_polyHomogDrift_iff_finrank_of_odd hd h𝒜,
    Matrix.rank, range_controllabilityMatrixFull_eq]

/-- Odd-degree variant of `prop_4_2_controllability` stated directly in terms of `Odd d`. -/
theorem prop_4_2_controllability_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    HpdsIsStronglyControllable 𝒜 B ↔ (controllabilityMatrixFull 𝒜 B).rank = n :=
  prop_4_2_controllability ((even_order_iff_odd_degree d).mpr hd) h𝒜 B

/-- Identification of the `2`-mode matricization `lastModeMatricize 𝒜` (for `k = 2`, `d = 1`) with
`Dynamics.polyLinMatrix 𝒜`. -/
theorem lastModeMatricize_one_eq_polyLinMatrix {n : ℕ} (𝒜 : CubicOrderTensor 2 n) :
    (lastModeMatricize (d := 1) 𝒜).submatrix id (finCongr (Nat.pow_one n).symm) =
      Dynamics.polyLinMatrix 𝒜 := by
  ext i j
  have hpsi : (cubicPsiEquiv 1 n).symm (Fin.cast (Nat.pow_one n).symm j) = fun _ ↦ j := by
    apply (cubicPsiEquiv 1 n).injective
    ext
    simp
  simp only [Matrix.submatrix_apply, id_eq, finCongr_apply, lastModeMatricize_apply, hpsi,
    Dynamics.polyLinMatrix_apply]
  congr 1
  funext q
  fin_cases q <;> rfl

/-- **Unconditional linear (`k = 2`, `d = 1`) reduction to Kalman's controllability rank
criterion**, proved strictly under standard Lean axioms (without invoking Jurdjevic–Kupka):
for any order-`2` tensor `𝒜`, `HpdsIsStronglyControllable 𝒜 B`, Kalman controllability
`Matrix.IsControllable (Dynamics.polyLinMatrix 𝒜) B`, full rank of `controllabilityMatrixFull 𝒜 B`,
and full rank of the classical Kalman matrix `Matrix.controllabilityMatrix (Dynamics.polyLinMatrix
𝒜) B` are all mutually equivalent, and their controllability ranks coincide. -/
theorem prop_4_2_kalman_reduction {n m : ℕ} (𝒜 : CubicOrderTensor 2 n)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (controllabilityMatrixFull (d := 1) 𝒜 B).rank =
        (Matrix.controllabilityMatrix (Dynamics.polyLinMatrix 𝒜) B).rank ∧
      (HpdsIsStronglyControllable (d := 1) 𝒜 B ↔
        Matrix.IsControllable (Dynamics.polyLinMatrix 𝒜) B) ∧
      (HpdsIsStronglyControllable (d := 1) 𝒜 B ↔
        (Matrix.controllabilityMatrix (Dynamics.polyLinMatrix 𝒜) B).rank = n) ∧
      (HpdsIsStronglyControllable (d := 1) 𝒜 B ↔
        (controllabilityMatrixFull (d := 1) 𝒜 B).rank = n) := by
  have hsub : LinearMap.range (controllabilityMatrixFull (d := 1) 𝒜 B).mulVecLin =
      Matrix.controllabilitySubspace (Dynamics.polyLinMatrix 𝒜) B := by
    rw [range_controllabilityMatrixFull_eq_polyReachableSubmodule le_rfl,
      Dynamics.polyReachableSubmodule_one_eq_reachableSubmodule,
      Matrix.controllabilitySubspace_eq_reachableSubmodule]
  have hrank_eq : (controllabilityMatrixFull (d := 1) 𝒜 B).rank =
      (Matrix.controllabilityMatrix (Dynamics.polyLinMatrix 𝒜) B).rank := by
    rw [Matrix.rank, hsub, ← Matrix.controllabilityRank_def, Matrix.controllabilityRank_eq_rank]
  have hkal : HpdsIsStronglyControllable (d := 1) 𝒜 B ↔
      Matrix.IsControllable (Dynamics.polyLinMatrix 𝒜) B :=
    Dynamics.isStronglyControllable_polyHomogDrift_one_iff 𝒜 B
  have hmat : Matrix.IsControllable (Dynamics.polyLinMatrix 𝒜) B ↔
      (Matrix.controllabilityMatrix (Dynamics.polyLinMatrix 𝒜) B).rank = n := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    exact ⟨fun h ↦ h.trans (Fintype.card_fin n), fun h ↦ h.trans (Fintype.card_fin n).symm⟩
  exact ⟨hrank_eq, hkal, hkal.trans hmat, (hkal.trans hmat).trans (by rw [hrank_eq])⟩

/-! ### 3. Kronecker-SVD subspace invariance, TTD controllability, Algorithm 4.1, and Remark 4.4 -/

/-- Kronecker mixed-product factorization of `lastModeMatricize 𝒜 * kroneckerMatPow X d` under a
reduced unitary SVD `X = U * diagonal σ * Vᵀ` over `ℝ`:
`A_{(k)} X^{[d]} = A_{(k)} U^{[d]} Σ^{[d]} (V^{[d]})ᵀ`. -/
theorem svd_kroneckerMatPow_factorization {d n c r : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) {X : Matrix (Fin n) (Fin c) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin c) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD X U σ V) :
    lastModeMatricize 𝒜 * kroneckerMatPow X d =
      lastModeMatricize 𝒜 * kroneckerMatPow U d *
        kroneckerMatPow (Matrix.diagonal σ) d * (kroneckerMatPow V d)ᵀ := by
  obtain ⟨_, _, _, _, hX⟩ := (Matrix.isUnitaryReducedSVD_def X U σ V).mp hSVD
  have hVh : (Vᴴ : Matrix (Fin r) (Fin c) ℝ) = Vᵀ := by
    ext a b; simp
  have hX' : X = U * Matrix.diagonal σ * Vᵀ := by
    simpa [hVh] using hX
  rw [hX', kroneckerMatPow_mul, kroneckerMatPow_mul, transpose_kroneckerMatPow]
  simp only [Matrix.mul_assoc]

/-- Column-space invariance of multilinear tensor evaluations: if `col(X₁) = col(X₂)`, then
`{𝒜 v_1 ⋯ v_d | ∀ p, v_p ∈ col(X₁)}` and `{𝒜 v_1 ⋯ v_d | ∀ p, v_p ∈ col(X₂)}` span the same
subspace of `ℝ^n`. -/
theorem span_hpdsMultilinear_congr_of_range_eq {d n c₁ c₂ : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) {X₁ : Matrix (Fin n) (Fin c₁) ℝ}
    {X₂ : Matrix (Fin n) (Fin c₂) ℝ}
    (hrange : LinearMap.range X₁.mulVecLin = LinearMap.range X₂.mulVecLin) :
    Submodule.span ℝ
        {w | ∃ v : Fin d → Fin n → ℝ,
          (∀ p, v p ∈ LinearMap.range X₁.mulVecLin) ∧ w = hpdsMultilinear 𝒜 v} =
      Submodule.span ℝ
        {w | ∃ v : Fin d → Fin n → ℝ,
          (∀ p, v p ∈ LinearMap.range X₂.mulVecLin) ∧ w = hpdsMultilinear 𝒜 v} := by
  rw [hrange]

/-- **Kronecker-SVD column-space invariance**: for any compact (reduced unitary) SVD
`X = U * diagonal σ * Vᵀ` over `ℝ`, the linear span of `{𝒜 v_1 ⋯ v_d | ∀ p, v_p ∈ col(X)}` and the
column space of `A_{(k)} X^{[d]}` coincide with those obtained by replacing `X` with `U`. -/
theorem span_hpdsMultilinear_eq_of_isUnitaryReducedSVD {d n c r : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) {X : Matrix (Fin n) (Fin c) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin c) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD X U σ V) :
    Submodule.span ℝ
        {w | ∃ v : Fin d → Fin n → ℝ,
          (∀ p, v p ∈ LinearMap.range X.mulVecLin) ∧ w = hpdsMultilinear 𝒜 v} =
      Submodule.span ℝ
        {w | ∃ v : Fin d → Fin n → ℝ,
          (∀ p, v p ∈ LinearMap.range U.mulVecLin) ∧ w = hpdsMultilinear 𝒜 v} ∧
      LinearMap.range (lastModeMatricize 𝒜 * kroneckerMatPow X d).mulVecLin =
        LinearMap.range (lastModeMatricize 𝒜 * kroneckerMatPow U d).mulVecLin := by
  have hU := (Matrix.range_U_eq_range_of_isUnitaryReducedSVD hSVD).symm
  refine ⟨span_hpdsMultilinear_congr_of_range_eq 𝒜 hU, ?_⟩
  rw [← multilinearBlockMat_hpdsMultilinear_eq_mul, ← multilinearBlockMat_hpdsMultilinear_eq_mul,
    range_multilinearBlockMat_hpdsMultilinear, range_multilinearBlockMat_hpdsMultilinear, hU]

/-- Canonical compact-SVD left singular vector matrix `U₁ ∈ ℝ^{n × rank(X)}` associated with nonzero
singular values of `X : Matrix (Fin n) (Fin c) ℝ`. -/
noncomputable def compactSVDLeftCols {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    Matrix (Fin n) (Fin X.rank) ℝ :=
  (Matrix.exists_unitary_reduced_svd X).choose

/-- Witness that `compactSVDLeftCols X` is the left singular matrix of a valid reduced unitary SVD
of `X`. -/
theorem exists_isUnitaryReducedSVD_compactSVDLeftCols {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    ∃ (V : Matrix (Fin c) (Fin X.rank) ℝ) (σ : Fin X.rank → ℝ),
      Matrix.IsUnitaryReducedSVD X (compactSVDLeftCols X) σ V := by
  obtain ⟨V, σ, hSVD, _⟩ := (Matrix.exists_unitary_reduced_svd X).choose_spec
  exact ⟨V, σ, hSVD⟩

/-- The columns of `compactSVDLeftCols X` are orthonormal (`IsUnitaryCols`). -/
theorem isUnitaryCols_compactSVDLeftCols {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    (compactSVDLeftCols X).IsUnitaryCols := by
  obtain ⟨V, σ, hSVD⟩ := exists_isUnitaryReducedSVD_compactSVDLeftCols X
  exact ((Matrix.isUnitaryReducedSVD_def X (compactSVDLeftCols X) σ V).mp hSVD).1

/-- The column space of `compactSVDLeftCols X` equals the column space of `X`. -/
theorem range_compactSVDLeftCols_eq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    LinearMap.range (compactSVDLeftCols X).mulVecLin = LinearMap.range X.mulVecLin := by
  obtain ⟨V, σ, hSVD⟩ := exists_isUnitaryReducedSVD_compactSVDLeftCols X
  exact Matrix.range_U_eq_range_of_isUnitaryReducedSVD hSVD

/-- Rank preservation `(compactSVDLeftCols X).rank = X.rank`. -/
@[simp, grind =]
theorem rank_compactSVDLeftCols {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    (compactSVDLeftCols X).rank = X.rank := by
  rw [Matrix.rank, range_compactSVDLeftCols_eq, ← Matrix.rank]

private lemma rank_le_height_fin {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) : X.rank ≤ n := by
  simpa using X.rank_le_card_height

/-- Cumulative SVD-compressed block prefix `[M_0, M_1, …, M_j]` for a general `d`-multilinear
evaluator `eval`, where `M_0 = B` and `M_{j+1} = compactSVDLeftCols (multilinearBlockMat eval
[M_0, …, M_j])`. -/
noncomputable def svdControllabilityPrefixPair {d n m : ℕ}
    (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ℕ → (c : ℕ) × Matrix (Fin n) (Fin c) ℝ
  | 0 => ⟨m, B⟩
  | j + 1 =>
      let prev := svdControllabilityPrefixPair eval B j
      let L := multilinearBlockMat eval prev.2
      ⟨prev.1 + L.rank, appendColsFin prev.2 (compactSVDLeftCols L)⟩

private lemma range_svdControllabilityPrefixPair {d n m : ℕ}
    {𝒜 : CubicOrderTensor (d + 1) n} {eval : (Fin d → Fin n → ℝ) → Fin n → ℝ}
    (heval : ∀ v, eval v = hpdsMultilinear 𝒜 v) (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    LinearMap.range (svdControllabilityPrefixPair eval B j).2.mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let prev := svdControllabilityPrefixPair eval B j
    let L := multilinearBlockMat eval prev.2
    change LinearMap.range (appendColsFin prev.2 (compactSVDLeftCols L)).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1)
    rw [range_appendColsFin, range_compactSVDLeftCols_eq]
    dsimp only [L, prev]
    rw [multilinearBlockMat_congr heval, range_multilinearBlockMat_hpdsMultilinear, ih,
      Dynamics.polyReachableSubmoduleUpTo_succ]

/-- One iteration of the compact-SVD controllability loop: appends all `d`-tuple evaluations of
columns of `R` and compresses via `compactSVDLeftCols`. -/
noncomputable def compressedReachStep {d n c : ℕ}
    (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) (R : Matrix (Fin n) (Fin c) ℝ) :
    (c' : ℕ) × Matrix (Fin n) (Fin c') ℝ :=
  let R_aug := appendColsFin R (multilinearBlockMat eval R)
  ⟨R_aug.rank, compactSVDLeftCols R_aug⟩

/-- Bounded while-loop `while j < n ∧ s < n` for iterative compact-SVD reachability basis
construction, executing at most `fuel` steps from state `(j, s, c, R)`. -/
noncomputable def compressedReachWhile {d n : ℕ}
    (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) :
    ℕ → ℕ → ℕ → ∀ (c : ℕ), Matrix (Fin n) (Fin c) ℝ → (c' : ℕ) × Matrix (Fin n) (Fin c') ℝ
  | 0, _, _, c, R => ⟨c, R⟩
  | fuel + 1, j, s, c, R =>
      if j < n ∧ s < n then
        let next := compressedReachStep eval R
        compressedReachWhile eval fuel (j + 1) next.1 next.1 next.2
      else ⟨c, R⟩

private lemma range_compressedReachWhile_aux {d n m : ℕ} (hd : 1 ≤ d)
    {𝒜 : CubicOrderTensor (d + 1) n} {eval : (Fin d → Fin n → ℝ) → Fin n → ℝ}
    (heval : ∀ v, eval v = hpdsMultilinear 𝒜 v) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∀ (fuel j s c : ℕ) (R : Matrix (Fin n) (Fin c) ℝ),
      j + fuel = n →
      LinearMap.range R.mulVecLin = Dynamics.polyReachableSubmoduleUpTo 𝒜 B j →
      ((j = 0 ∧ s = 0) ∨
        (1 ≤ j ∧ s = Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B j))) →
      LinearMap.range (compressedReachWhile eval fuel j s c R).2.mulVecLin =
        Dynamics.polyReachableSubmodule 𝒜 B := by
  intro fuel
  induction fuel with
  | zero =>
    intro j s c R hj hR _
    have hjn : j = n := by omega
    subst hjn
    change LinearMap.range R.mulVecLin = Dynamics.polyReachableSubmodule 𝒜 B
    rw [hR]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact Subsingleton.elim _ _
    · refine le_antisymm (Dynamics.polyReachableSubmoduleUpTo_le 𝒜 B j) ?_
      rw [← Dynamics.polyReachableSubmoduleUpTo_pred_eq hd 𝒜 B]
      exact Dynamics.polyReachableSubmoduleUpTo_mono 𝒜 B (Nat.sub_le j 1)
  | succ fuel ih =>
    intro j s c R hj hR hs
    have hjn : j < n := by omega
    dsimp only [compressedReachWhile]
    by_cases hsn : s < n
    · have hcond : j < n ∧ s < n := ⟨hjn, hsn⟩
      let next := compressedReachStep eval R
      change LinearMap.range
        (if j < n ∧ s < n then compressedReachWhile eval fuel (j + 1) next.1 next.1 next.2
          else ⟨c, R⟩).2.mulVecLin = Dynamics.polyReachableSubmodule 𝒜 B
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
      let R_aug := appendColsFin R (multilinearBlockMat eval R)
      have hrange_next : LinearMap.range R_aug.mulVecLin =
          Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1) := by
        dsimp [R_aug]
        rw [range_appendColsFin, multilinearBlockMat_congr heval,
          range_multilinearBlockMat_hpdsMultilinear, hR, Dynamics.polyReachableSubmoduleUpTo_succ]
      have hnext_range :
          LinearMap.range next.2.mulVecLin =
            Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1) :=
        (range_compactSVDLeftCols_eq R_aug).trans hrange_next
      have hnext_s :
          next.1 = Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1)) := by
        change R_aug.rank = Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B (j + 1))
        rw [Matrix.rank, hrange_next]
      exact ih (j + 1) next.1 next.1 next.2 (by omega) hnext_range
        (Or.inr ⟨Nat.succ_pos j, hnext_s⟩)
    · have hnot : ¬ (j < n ∧ s < n) := fun hc ↦ hsn hc.2
      let next := compressedReachStep eval R
      change LinearMap.range
        (if j < n ∧ s < n then compressedReachWhile eval fuel (j + 1) next.1 next.1 next.2
          else ⟨c, R⟩).2.mulVecLin = Dynamics.polyReachableSubmodule 𝒜 B
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
      change LinearMap.range R.mulVecLin = Dynamics.polyReachableSubmodule 𝒜 B
      rw [hR]
      rcases hs with ⟨_, rfl⟩ | ⟨_, hs_eq⟩
      · omega
      · have hns : n ≤ Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B j) := by omega
        have hle : Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B j) ≤ n := by
          simpa [Module.finrank_fin_fun] using
            (Dynamics.polyReachableSubmoduleUpTo 𝒜 B j).finrank_le
        have htop : Dynamics.polyReachableSubmoduleUpTo 𝒜 B j = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [Module.finrank_fin_fun]; exact le_antisymm hle hns)
        refine le_antisymm (Dynamics.polyReachableSubmoduleUpTo_le 𝒜 B j) ?_
        rw [htop]
        exact le_top

/-- Generic operation-count accumulator along `compressedReachWhile` summing `stepCost c` over all
executed loop iterations. -/
noncomputable def compressedReachWhileOps {d n : ℕ} (stepCost : ℕ → ℕ)
    (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) :
    ℕ → ℕ → ℕ → ∀ (c : ℕ), Matrix (Fin n) (Fin c) ℝ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, j, s, c, R =>
      if j < n ∧ s < n then
        let next := compressedReachStep eval R
        stepCost c + compressedReachWhileOps stepCost eval fuel (j + 1) next.1 next.1 next.2
      else 0

private lemma compressedReachWhileOps_tail_le {d n : ℕ} {stepCost : ℕ → ℕ}
    (hmono : Monotone stepCost) (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ) :
    ∀ (fuel j s c : ℕ) (R : Matrix (Fin n) (Fin c) ℝ),
      c ≤ n → compressedReachWhileOps stepCost eval fuel j s c R ≤ fuel * stepCost n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; simp [compressedReachWhileOps]
  | succ fuel ih =>
    intro j s c R hcn
    dsimp only [compressedReachWhileOps]
    split_ifs with hcond
    · have hnext_le : (compressedReachStep eval R).1 ≤ n := rank_le_height_fin _
      have hrec := ih (j + 1) (compressedReachStep eval R).1 (compressedReachStep eval R).1
        (compressedReachStep eval R).2 hnext_le
      have hstep : stepCost c ≤ stepCost n := hmono hcn
      calc stepCost c + compressedReachWhileOps stepCost eval fuel (j + 1)
              (compressedReachStep eval R).1 (compressedReachStep eval R).1
              (compressedReachStep eval R).2
          ≤ stepCost n + fuel * stepCost n := Nat.add_le_add hstep hrec
        _ = (fuel + 1) * stepCost n := by ring
    · exact Nat.zero_le _

private lemma compressedReachWhileOps_le_first_add_tail {d n m : ℕ} {stepCost : ℕ → ℕ}
    (hmono : Monotone stepCost) (eval : (Fin d → Fin n → ℝ) → Fin n → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    compressedReachWhileOps stepCost eval n 0 0 m B ≤
      stepCost m + (n - 1) * stepCost n := by
  cases n with
  | zero => simp [compressedReachWhileOps]
  | succ n' =>
    dsimp only [compressedReachWhileOps]
    have hcond : 0 < n' + 1 ∧ 0 < n' + 1 := ⟨Nat.succ_pos n', Nat.succ_pos n'⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
    have hnext_le : (compressedReachStep eval B).1 ≤ n' + 1 := rank_le_height_fin _
    have htail := compressedReachWhileOps_tail_le hmono eval n' 1
      (compressedReachStep eval B).1 (compressedReachStep eval B).1
      (compressedReachStep eval B).2 hnext_le
    simp only [Nat.add_sub_cancel]
    exact Nat.add_le_add_left htail (stepCost m)

private lemma add_pow_le_two_mul_pow (c : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    c + c ^ d ≤ 2 * c ^ d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp
  · have hle : c ≤ c ^ d := by
      calc c = c ^ 1 := (Nat.pow_one c).symm
        _ ≤ c ^ d := Nat.pow_le_pow_right hc hd
    omega

/-- Column count of the `j`-th cumulative TTD controllability prefix `[M_0, …, M_j]`. -/
noncomputable def ttdControllabilityCols {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) : ℕ :=
  (svdControllabilityPrefixPair (ttdMultilinearEval T) B j).1

/-- Cumulative `j`-th TTD controllability prefix `[M_0, …, M_j]`. -/
noncomputable def controllabilityPrefixTTD {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    Matrix (Fin n) (Fin (ttdControllabilityCols T B j)) ℝ :=
  (svdControllabilityPrefixPair (ttdMultilinearEval T) B j).2

/-- TTD-based HPDS controllability matrix `R_TTD = [M_0, M_1, …, M_{n-1}]`. -/
noncomputable def controllabilityMatrixTTD {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (ttdControllabilityCols T B (n - 1))) ℝ :=
  controllabilityPrefixTTD T B (n - 1)

/-- Definitional expansion of `controllabilityMatrixTTD`. -/
theorem controllabilityMatrixTTD_def {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    controllabilityMatrixTTD T B = controllabilityPrefixTTD T B (n - 1) :=
  rfl

/-- Exact column-space equality between `controllabilityMatrixTTD T B` and
`Dynamics.polyReachableSubmoduleUpTo T.eval B (n - 1)`. -/
theorem range_controllabilityMatrixTTD_eq {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (controllabilityMatrixTTD T B).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo T.eval B (n - 1) :=
  range_svdControllabilityPrefixPair (ttdMultilinearEval_eq_hpdsMultilinear T) B (n - 1)

/-- Rank equality `(controllabilityMatrixTTD T B).rank = (controllabilityMatrixFull T.eval B).rank`.
-/
theorem rank_controllabilityMatrixTTD_eq_full {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (controllabilityMatrixTTD T B).rank = (controllabilityMatrixFull T.eval B).rank := by
  rw [Matrix.rank, Matrix.rank, range_controllabilityMatrixTTD_eq,
    range_controllabilityMatrixFull_eq]

/-- **Necessary and sufficient controllability criterion for odd-degree TTD-based HPDSs**:
for even tensor order `k = d + 1` (odd degree `d`) and an almost symmetric TTD-represented dynamic
tensor `T`, the TTD-based HPDS `ẋ = ttdHpdsDrift T x + B u` is strongly controllable on `ℝ^n` if
and only if `controllabilityMatrixTTD T B` has full rank `n`. -/
theorem cor_4_3_ttd_controllability {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))] (hk : Even (d + 1))
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (h𝒜 : IsAlmostSymmetric T.eval) (B : Matrix (Fin n) (Fin m) ℝ) :
    Dynamics.IsStronglyControllable (ttdHpdsDrift T) B ↔
      (controllabilityMatrixTTD T B).rank = n := by
  have hdrift : ttdHpdsDrift T = hpdsDrift T.eval := funext (ttdHpdsDrift_eq_hpdsDrift T)
  rw [hdrift, ← hpdsIsStronglyControllable_def, prop_4_2_controllability hk h𝒜 B,
    rank_controllabilityMatrixTTD_eq_full]

/-- Packaged `ExactTTD` formulation of `cor_4_3_ttd_controllability`. -/
theorem cor_4_3_exactTTD_controllability {d n m : ℕ} (hk : Even (d + 1))
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (E : ExactTTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    let _ : NeZero (E.ranks 0) := ⟨by rw [E.rank_zero]; decide⟩
    let _ : NeZero (E.ranks (Fin.last (d + 1))) := ⟨by rw [E.rank_last]; decide⟩
    Dynamics.IsStronglyControllable (ttdHpdsDrift E.tt) B ↔
      (controllabilityMatrixTTD E.tt B).rank = n := by
  let _ : NeZero (E.ranks 0) := ⟨by rw [E.rank_zero]; decide⟩
  let _ : NeZero (E.ranks (Fin.last (d + 1))) := ⟨by rw [E.rank_last]; decide⟩
  have heval : E.tt.eval = 𝒜 := E.eval_eq
  exact cor_4_3_ttd_controllability hk E.tt (heval.symm ▸ h𝒜) B

/-- Output column count of the iterative compact-SVD TTD controllability procedure. -/
noncomputable def alg3TTDCols {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  (compressedReachWhile (ttdMultilinearEval T) n 0 0 m B).1

/-- Iterative compact-SVD TTD controllability matrix with early rank-`n` termination. -/
noncomputable def alg3TTDControllability {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (alg3TTDCols T B)) ℝ :=
  (compressedReachWhile (ttdMultilinearEval T) n 0 0 m B).2

/-- For `d ≥ 1` (`k ≥ 2`), the iterative matrix `alg3TTDControllability T B` spans the exact
multilinear reachability submodule `Dynamics.polyReachableSubmodule T.eval B`. -/
theorem range_alg3TTDControllability_eq {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))] (hd : 1 ≤ d)
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (alg3TTDControllability T B).mulVecLin =
      Dynamics.polyReachableSubmodule T.eval B :=
  range_compressedReachWhile_aux hd (ttdMultilinearEval_eq_hpdsMultilinear T) B n 0 0 m B
    (Nat.zero_add n) rfl (Or.inl ⟨rfl, rfl⟩)

/-- Correctness of the iterative compact-SVD TTD controllability construction: for even `k = d + 1`
and almost symmetric `T.eval`, `(alg3TTDControllability T B).rank = (controllabilityMatrixTTD T
B).rank`, and strong controllability holds if and only if `(alg3TTDControllability T B).rank = n`.
-/
theorem alg3_ttd_controllability_iff {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))] (hk : Even (d + 1))
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (h𝒜 : IsAlmostSymmetric T.eval) (B : Matrix (Fin n) (Fin m) ℝ) :
    (alg3TTDControllability T B).rank = (controllabilityMatrixTTD T B).rank ∧
      (Dynamics.IsStronglyControllable (ttdHpdsDrift T) B ↔
        (alg3TTDControllability T B).rank = n) := by
  have hd : Odd d := (even_order_iff_odd_degree d).mp hk
  have hd1 : 1 ≤ d := by rcases hd with ⟨q, rfl⟩; omega
  have hrank : (alg3TTDControllability T B).rank = (controllabilityMatrixTTD T B).rank := by
    rw [Matrix.rank, Matrix.rank, range_alg3TTDControllability_eq hd1,
      range_controllabilityMatrixTTD_eq, Dynamics.polyReachableSubmoduleUpTo_pred_eq hd1]
  exact ⟨hrank, (cor_4_3_ttd_controllability hk T h𝒜 B).trans (by rw [hrank])⟩

/-- Scalar multiplication count to evaluate `ttdMultilinearEval T v` on one `d`-tuple of vectors in
`ℝ^n`: mode-2 contractions `V^{(p)} ×_2 v_p` across `p < d`, sequential `1 × r_p` by `r_p × r_{p+1}`
products, and final `r_d × n` readout. -/
def ttTupleEvalOps (d n : ℕ) (r : Fin (d + 2) → ℕ) : ℕ :=
  (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) +
    (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) +
    r ⟨d, by omega⟩ * n

/-- Arithmetic cost `n^2 * cols` of thin singular value decomposition on an `n × cols` matrix. -/
def compactSVDOps (n cols : ℕ) : ℕ :=
  n ^ 2 * cols

/-- Single-iteration arithmetic operation count of iterative TTD controllability at column count
`c`. -/
def alg3StepOps (d n : ℕ) (r : Fin (d + 2) → ℕ) (c : ℕ) : ℕ :=
  c ^ d * ttTupleEvalOps d n r + compactSVDOps n (c + c ^ d)

/-- Total arithmetic operation count accumulated along all executed iterations of the iterative TTD
controllability procedure. -/
noncomputable def ttdControllabilityOps {d n m : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  compressedReachWhileOps (alg3StepOps d n r) (ttdMultilinearEval T) n 0 0 m B

/-- Upper bound `ttTupleEvalOps d n r ≤ 2 * (d + 1) * n * rMax ^ 2` for `1 ≤ n` when boundary
TT-ranks are `1` and interior TT-ranks are at most `rMax` (`1 ≤ rMax`). -/
theorem ttTupleEvalOps_le {d n rMax : ℕ} {r : Fin (d + 2) → ℕ} (hn : 1 ≤ n)
    (hr0 : r 0 = 1) (hrlast : r (Fin.last (d + 1)) = 1) (hr1 : 1 ≤ rMax)
    (hint : ∀ p : Fin (d + 2), 0 < p.1 → p.1 < d + 1 → r p ≤ rMax) :
    ttTupleEvalOps d n r ≤ 2 * (d + 1) * n * rMax ^ 2 := by
  have hr_all : ∀ p : Fin (d + 2), r p ≤ rMax := fun p ↦ by
    by_cases hp0 : p.1 = 0
    · rw [show p = 0 from Fin.ext hp0, hr0]; exact hr1
    · by_cases hpk : p.1 = d + 1
      · rw [show p = Fin.last (d + 1) from Fin.ext hpk, hrlast]; exact hr1
      · exact hint p (Nat.pos_of_ne_zero hp0) (by have := p.2; omega)
  have hsum1 : (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) ≤
      d * (n * rMax ^ 2) := by
    calc (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩)
        ≤ ∑ _ : Fin d, rMax * n * rMax :=
          Finset.sum_le_sum fun p _ ↦
            Nat.mul_le_mul (Nat.mul_le_mul_right n (hr_all _)) (hr_all _)
      _ = d * (rMax * n * rMax) := by simp
      _ = d * (n * rMax ^ 2) := by ring
  have hsum2 : (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) ≤
      d * (n * rMax ^ 2) := by
    calc (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩)
        ≤ ∑ _ : Fin d, 1 * (rMax * rMax) :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [one_mul]; exact Nat.mul_le_mul (hr_all _) (hr_all _)
      _ ≤ ∑ _ : Fin d, n * (rMax * rMax) :=
          Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _ hn
      _ = d * (n * (rMax * rMax)) := by simp
      _ = d * (n * rMax ^ 2) := by ring
  have hlast : r ⟨d, by omega⟩ * n ≤ 2 * (n * rMax ^ 2) := by
    calc r ⟨d, by omega⟩ * n ≤ rMax * n := Nat.mul_le_mul_right n (hr_all _)
      _ = n * (rMax * 1) := by ring
      _ ≤ n * (rMax * rMax) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left rMax hr1)
      _ ≤ 2 * (n * rMax ^ 2) := by ring_nf; omega
  unfold ttTupleEvalOps
  calc (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) +
          (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) + r ⟨d, by omega⟩ * n
      ≤ d * (n * rMax ^ 2) + d * (n * rMax ^ 2) + 2 * (n * rMax ^ 2) :=
        Nat.add_le_add (Nat.add_le_add hsum1 hsum2) hlast
    _ = 2 * (d + 1) * n * rMax ^ 2 := by ring

/-- **Time complexity bound for TTD controllability matrix construction**
(`\mathcal{O}(k m^{k-1} n r^2 + k n^{k+1} r^2 + m^{k-1} n^2 + n^{k+2})`, where `k = d + 1`):
when `1 ≤ d`, boundary TT-ranks are `1`, and interior TT-ranks are at most `rMax` (`1 ≤ rMax`),
`ttdControllabilityOps T B` is bounded by twice the explicit four-term complexity polynomial. -/
theorem remark_4_4_ttd_controllability_ops {d n m rMax : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))] (hd : 1 ≤ d)
    (hr0 : r 0 = 1) (hrlast : r (Fin.last (d + 1)) = 1) (hr1 : 1 ≤ rMax)
    (hint : ∀ p : Fin (d + 2), 0 < p.1 → p.1 < d + 1 → r p ≤ rMax)
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    let k := d + 1
    ttdControllabilityOps T B ≤
      2 * (k * m ^ (k - 1) * n * rMax ^ 2 + k * n ^ (k + 1) * rMax ^ 2 +
        m ^ (k - 1) * n ^ 2 + n ^ (k + 2)) := by
  intro k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ttdControllabilityOps, compressedReachWhileOps]
  · have hmono : Monotone (alg3StepOps d n r) := fun a b hab ↦ by
      unfold alg3StepOps compactSVDOps
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab d))
        (Nat.mul_le_mul_left _ (Nat.add_le_add hab (Nat.pow_le_pow_left hab d)))
    have hloop := compressedReachWhileOps_le_first_add_tail hmono (ttdMultilinearEval T) B
    have htt := ttTupleEvalOps_le hn hr0 hrlast hr1 hint
    have hstep : ∀ c : ℕ, alg3StepOps d n r c ≤
        2 * (k * c ^ d * n * rMax ^ 2 + c ^ d * n ^ 2) := fun c ↦ by
      have h1 : c ^ d * ttTupleEvalOps d n r ≤ c ^ d * (2 * k * n * rMax ^ 2) :=
        Nat.mul_le_mul_left (c ^ d) htt
      have h2 : compactSVDOps n (c + c ^ d) ≤ n ^ 2 * (2 * c ^ d) :=
        Nat.mul_le_mul_left (n ^ 2) (add_pow_le_two_mul_pow c hd)
      unfold alg3StepOps
      calc c ^ d * ttTupleEvalOps d n r + compactSVDOps n (c + c ^ d)
          ≤ c ^ d * (2 * k * n * rMax ^ 2) + n ^ 2 * (2 * c ^ d) := Nat.add_le_add h1 h2
        _ = 2 * (k * c ^ d * n * rMax ^ 2 + c ^ d * n ^ 2) := by ring
    have hkm1 : k - 1 = d := rfl
    have hk1 : n ^ (k + 1) = n * n ^ d * n := by
      change n ^ (d + 2) = n * n ^ d * n
      rw [Nat.pow_succ, Nat.pow_succ]
      ring
    have hk2 : n ^ (k + 2) = n * (n ^ d * n ^ 2) := by
      change n ^ (d + 3) = n * (n ^ d * n ^ 2)
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      ring
    have htail : (n - 1) * alg3StepOps d n r n ≤
        2 * (k * n ^ (k + 1) * rMax ^ 2 + n ^ (k + 2)) := by
      calc (n - 1) * alg3StepOps d n r n
          ≤ n * alg3StepOps d n r n := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
        _ ≤ n * (2 * (k * n ^ d * n * rMax ^ 2 + n ^ d * n ^ 2)) :=
            Nat.mul_le_mul_left n (hstep n)
        _ = 2 * (k * (n * n ^ d * n) * rMax ^ 2 + n * (n ^ d * n ^ 2)) := by ring
        _ = 2 * (k * n ^ (k + 1) * rMax ^ 2 + n ^ (k + 2)) := by rw [← hk1, ← hk2]
    unfold ttdControllabilityOps
    calc compressedReachWhileOps (alg3StepOps d n r) (ttdMultilinearEval T) n 0 0 m B
        ≤ alg3StepOps d n r m + (n - 1) * alg3StepOps d n r n := hloop
      _ ≤ 2 * (k * m ^ d * n * rMax ^ 2 + m ^ d * n ^ 2) +
            2 * (k * n ^ (k + 1) * rMax ^ 2 + n ^ (k + 2)) :=
          Nat.add_le_add (hstep m) htail
      _ = 2 * (k * m ^ (k - 1) * n * rMax ^ 2 + k * n ^ (k + 1) * rMax ^ 2 +
            m ^ (k - 1) * n ^ 2 + n ^ (k + 2)) := by rw [hkm1]; ring

/-! ### 4. HTD controllability, Algorithm 4.2, and Remark 4.6 -/

/-- Column count of the `j`-th cumulative HTD controllability prefix `[M_0, …, M_j]`. -/
noncomputable def htdControllabilityCols {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) : ℕ :=
  (svdControllabilityPrefixPair (htdMultilinearEval H) B j).1

/-- Cumulative `j`-th HTD controllability prefix `[M_0, …, M_j]`. -/
noncomputable def controllabilityPrefixHTD {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    Matrix (Fin n) (Fin (htdControllabilityCols H B j)) ℝ :=
  (svdControllabilityPrefixPair (htdMultilinearEval H) B j).2

/-- HTD-based HPDS controllability matrix `R_HTD = [M_0, M_1, …, M_{n-1}]`. -/
noncomputable def controllabilityMatrixHTD {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (htdControllabilityCols H B (n - 1))) ℝ :=
  controllabilityPrefixHTD H B (n - 1)

/-- Definitional expansion of `controllabilityMatrixHTD`. -/
theorem controllabilityMatrixHTD_def {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    controllabilityMatrixHTD H B = controllabilityPrefixHTD H B (n - 1) :=
  rfl

/-- Exact column-space equality between `controllabilityMatrixHTD H B` and
`Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1)`. -/
theorem range_controllabilityMatrixHTD_eq {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (controllabilityMatrixHTD H B).mulVecLin =
      Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1) :=
  range_svdControllabilityPrefixPair (htdMultilinearEval_eq_hpdsMultilinear H) B (n - 1)

/-- Rank equality `(controllabilityMatrixHTD H B).rank = (controllabilityMatrixFull 𝒜 B).rank`. -/
theorem rank_controllabilityMatrixHTD_eq_full {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    (controllabilityMatrixHTD H B).rank = (controllabilityMatrixFull 𝒜 B).rank := by
  rw [Matrix.rank, Matrix.rank, range_controllabilityMatrixHTD_eq,
    range_controllabilityMatrixFull_eq]

/-- **Necessary and sufficient controllability criterion for odd-degree HTD-based HPDSs**:
for even tensor order `k = d + 1` (odd degree `d`), an almost symmetric dynamic tensor `𝒜`, and any
exact HTD `H : ExactHTD 𝒜`, the HTD-based HPDS `ẋ = htdHpdsDrift H x + B u` is strongly
controllable on `ℝ^n` if and only if `controllabilityMatrixHTD H B` has full rank `n`. -/
theorem cor_4_5_htd_controllability {d n m : ℕ} (hk : Even (d + 1))
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    Dynamics.IsStronglyControllable (htdHpdsDrift H) B ↔
      (controllabilityMatrixHTD H B).rank = n := by
  have hdrift : htdHpdsDrift H = hpdsDrift 𝒜 := funext (htdHpdsDrift_eq_hpdsDrift H)
  rw [hdrift, ← hpdsIsStronglyControllable_def, prop_4_2_controllability hk h𝒜 B,
    rank_controllabilityMatrixHTD_eq_full]

/-- Output column count of the iterative compact-SVD HTD controllability procedure. -/
noncomputable def alg4HTDCols {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  (compressedReachWhile (htdMultilinearEval H) n 0 0 m B).1

/-- Iterative compact-SVD HTD controllability matrix with early rank-`n` termination. -/
noncomputable def alg4HTDControllability {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (alg4HTDCols H B)) ℝ :=
  (compressedReachWhile (htdMultilinearEval H) n 0 0 m B).2

/-- For `d ≥ 1` (`k ≥ 2`), the iterative matrix `alg4HTDControllability H B` spans the exact
multilinear reachability submodule `Dynamics.polyReachableSubmodule 𝒜 B`. -/
theorem range_alg4HTDControllability_eq {d n m : ℕ} (hd : 1 ≤ d)
    {𝒜 : CubicOrderTensor (d + 1) n} (H : ExactHTD (n := fun _ ↦ n) 𝒜)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range (alg4HTDControllability H B).mulVecLin =
      Dynamics.polyReachableSubmodule 𝒜 B :=
  range_compressedReachWhile_aux hd (htdMultilinearEval_eq_hpdsMultilinear H) B n 0 0 m B
    (Nat.zero_add n) rfl (Or.inl ⟨rfl, rfl⟩)

/-- Correctness of the iterative compact-SVD HTD controllability construction: for even `k = d + 1`
and almost symmetric `𝒜`, `(alg4HTDControllability H B).rank = (controllabilityMatrixHTD H B).rank`,
and strong controllability holds if and only if `(alg4HTDControllability H B).rank = n`. -/
theorem alg4_htd_controllability_iff {d n m : ℕ} (hk : Even (d + 1))
    {𝒜 : CubicOrderTensor (d + 1) n} (h𝒜 : IsAlmostSymmetric 𝒜)
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) :
    (alg4HTDControllability H B).rank = (controllabilityMatrixHTD H B).rank ∧
      (Dynamics.IsStronglyControllable (htdHpdsDrift H) B ↔
        (alg4HTDControllability H B).rank = n) := by
  have hd : Odd d := (even_order_iff_odd_degree d).mp hk
  have hd1 : 1 ≤ d := by rcases hd with ⟨q, rfl⟩; omega
  have hrank : (alg4HTDControllability H B).rank = (controllabilityMatrixHTD H B).rank := by
    rw [Matrix.rank, Matrix.rank, range_alg4HTDControllability_eq hd1,
      range_controllabilityMatrixHTD_eq, Dynamics.polyReachableSubmoduleUpTo_pred_eq hd1]
  exact ⟨hrank, (cor_4_5_htd_controllability hk h𝒜 H B).trans (by rw [hrank])⟩

/-- Node-level bottom-up multiplication count for one `d`-tuple contraction on `t : HTDTree
(d + 1)`: leaf mode contractions `v_pᵀ U_p` (`p ≠ Fin.last d`) cost `n * r_p`, and internal branches
`(U_{Q_l} ⊗ U_{Q_r}) G_Q` cost `rowDim * r_{Q_l} * r_{Q_r} * (1 + r_Q)` where `rowDim = n` on
ancestors of the output mode `Fin.last d` and `1` elsewhere. -/
def htdTreeTupleOps {d : ℕ} (n : ℕ) :
    (t : HTDTree (d + 1)) → HTDRanks t → ℕ
  | .leaf p, ranks => if p = Fin.last d then 0 else n * ranks .here
  | .branch l r, ranks =>
      let rowDim := if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1
      rowDim * ranks (.left .here) * ranks (.right .here) * (1 + ranks .here) +
        htdTreeTupleOps n l (fun w ↦ ranks (.left w)) +
        htdTreeTupleOps n r (fun w ↦ ranks (.right w))

/-- Single-iteration arithmetic operation count of iterative HTD controllability at column count
`c`. -/
def alg4StepOps {d : ℕ} (n : ℕ) (t : HTDTree (d + 1)) (ranks : HTDRanks t) (c : ℕ) : ℕ :=
  c ^ d * htdTreeTupleOps n t ranks + compactSVDOps n (c + c ^ d)

/-- Total arithmetic operation count accumulated along all executed iterations of the iterative HTD
controllability procedure. -/
noncomputable def htdControllabilityOps {d n m : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ ↦ n) 𝒜) (B : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  compressedReachWhileOps (alg4StepOps n H.tree H.ranks) (htdMultilinearEval H) n 0 0 m B

/-- Upper bound `htdTreeTupleOps n t ranks ≤ 3 * (d + 1) * n * rMax ^ 3` on any valid dimension tree
`t : HTDTree (d + 1)` with hierarchical ranks bounded by `rMax` (`1 ≤ rMax`, `1 ≤ n`). -/
theorem htdTreeTupleOps_le {d n rMax : ℕ} {t : HTDTree (d + 1)} (ht : t.IsValid)
    {ranks : HTDRanks t} (hn : 1 ≤ n) (hr1 : 1 ≤ rMax)
    (hr : ∀ w : HTDPath (d + 1) t, ranks w ≤ rMax) :
    htdTreeTupleOps n t ranks ≤ 3 * (d + 1) * n * rMax ^ 3 := by
  have hgen : ∀ {t' : HTDTree (d + 1)} {ranks' : HTDRanks t'},
      (∀ w : HTDPath (d + 1) t', ranks' w ≤ rMax) →
      htdTreeTupleOps n t' ranks' ≤
        t'.leafCount * (n * rMax ^ 3) + t'.branchCount * (2 * n * rMax ^ 3) := by
    intro t'
    induction t' with
    | leaf p =>
      intro ranks' hr'
      change (if p = Fin.last d then 0 else n * ranks' .here) ≤
        1 * (n * rMax ^ 3) + 0 * (2 * n * rMax ^ 3)
      simp only [one_mul, zero_mul, add_zero]
      split_ifs
      · exact Nat.zero_le _
      · have hr_cub : ranks' .here ≤ rMax ^ 3 := by
          calc ranks' .here ≤ rMax := hr' .here
            _ = rMax * 1 * 1 := by ring
            _ ≤ rMax * rMax * rMax :=
                Nat.mul_le_mul (Nat.mul_le_mul_left rMax hr1) hr1
            _ = rMax ^ 3 := by ring
        exact Nat.mul_le_mul_left n hr_cub
    | branch l r ihl ihr =>
      intro ranks' hr'
      have hL := ihl (fun w ↦ hr' (.left w))
      have hR := ihr (fun w ↦ hr' (.right w))
      have hrow : (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) ≤ n := by
        split_ifs
        · exact le_rfl
        · exact hn
      have h1r : 1 + ranks' .here ≤ 2 * rMax := by have := hr' .here; omega
      have hB :
          (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) *
            ranks' (.left .here) * ranks' (.right .here) * (1 + ranks' .here) ≤
          2 * n * rMax ^ 3 := by
        calc (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) *
              ranks' (.left .here) * ranks' (.right .here) * (1 + ranks' .here)
            ≤ n * rMax * rMax * (2 * rMax) :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul hrow (hr' (.left .here))) (hr' (.right .here))) h1r
          _ = 2 * n * rMax ^ 3 := by ring
      calc htdTreeTupleOps n (.branch l r) ranks'
          = (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) *
              ranks' (.left .here) * ranks' (.right .here) * (1 + ranks' .here) +
              htdTreeTupleOps n l (fun w ↦ ranks' (.left w)) +
              htdTreeTupleOps n r (fun w ↦ ranks' (.right w)) := rfl
        _ ≤ 2 * n * rMax ^ 3 +
              (l.leafCount * (n * rMax ^ 3) + l.branchCount * (2 * n * rMax ^ 3)) +
              (r.leafCount * (n * rMax ^ 3) + r.branchCount * (2 * n * rMax ^ 3)) :=
            Nat.add_le_add (Nat.add_le_add hB hL) hR
        _ = (l.leafCount + r.leafCount) * (n * rMax ^ 3) +
              (1 + l.branchCount + r.branchCount) * (2 * n * rMax ^ 3) := by ring
        _ = (HTDTree.branch l r).leafCount * (n * rMax ^ 3) +
              (HTDTree.branch l r).branchCount * (2 * n * rMax ^ 3) := rfl
  have hbound := hgen hr
  have hleaf : t.leafCount = d + 1 := ht.leafCount_eq
  have hbranch : t.branchCount ≤ d + 1 := by have := ht.branchCount_add_one_eq; omega
  calc htdTreeTupleOps n t ranks
      ≤ t.leafCount * (n * rMax ^ 3) + t.branchCount * (2 * n * rMax ^ 3) := hbound
    _ ≤ (d + 1) * (n * rMax ^ 3) + (d + 1) * (2 * n * rMax ^ 3) := by
        rw [hleaf]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbranch) _
    _ = 3 * (d + 1) * n * rMax ^ 3 := by ring

/-- **Time complexity bound for HTD controllability matrix construction**
(`\mathcal{O}(m^{k-1} k n r^3 + m^{k-1} n^2 + n^{k+1} k r^3 + n^{k+2})`, where `k = d + 1`):
when `1 ≤ d` and every hierarchical node rank of `H` is at most `rMax` (`1 ≤ rMax`),
`htdControllabilityOps H B` is bounded by three times the explicit four-term complexity polynomial.
-/
theorem remark_4_6_htd_controllability_ops {d n m rMax : ℕ} (hd : 1 ≤ d)
    {𝒜 : CubicOrderTensor (d + 1) n} (H : ExactHTD (n := fun _ ↦ n) 𝒜)
    (hr1 : 1 ≤ rMax) (hr : ∀ w : HTDPath (d + 1) H.tree, H.ranks w ≤ rMax)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    let k := d + 1
    htdControllabilityOps H B ≤
      3 * (m ^ (k - 1) * k * n * rMax ^ 3 + m ^ (k - 1) * n ^ 2 +
        n ^ (k + 1) * k * rMax ^ 3 + n ^ (k + 2)) := by
  intro k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [htdControllabilityOps, compressedReachWhileOps]
  · have hmono : Monotone (alg4StepOps n H.tree H.ranks) := fun a b hab ↦
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab d))
        (Nat.mul_le_mul_left _ (Nat.add_le_add hab (Nat.pow_le_pow_left hab d)))
    have hloop := compressedReachWhileOps_le_first_add_tail hmono (htdMultilinearEval H) B
    have htree := htdTreeTupleOps_le H.valid_tree hn hr1 hr
    have hstep : ∀ c : ℕ, alg4StepOps n H.tree H.ranks c ≤
        3 * (c ^ d * k * n * rMax ^ 3 + c ^ d * n ^ 2) := fun c ↦ by
      have h1 := Nat.mul_le_mul_left (c ^ d) htree
      have h2 : compactSVDOps n (c + c ^ d) ≤ 3 * (c ^ d * n ^ 2) := by
        have hp := Nat.mul_le_mul_left (n ^ 2) (add_pow_le_two_mul_pow c hd)
        unfold compactSVDOps; nlinarith
      exact (Nat.add_le_add h1 h2).trans_eq (by dsimp [k]; ring)
    have hk1 : n ^ (k + 1) = n * n ^ d * n := by
      change n ^ (d + 2) = n * n ^ d * n; rw [Nat.pow_succ, Nat.pow_succ]; ring
    have hk2 : n ^ (k + 2) = n * (n ^ d * n ^ 2) := by
      change n ^ (d + 3) = n * (n ^ d * n ^ 2); rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    have htail : (n - 1) * alg4StepOps n H.tree H.ranks n ≤
        3 * (n ^ (k + 1) * k * rMax ^ 3 + n ^ (k + 2)) := by
      calc (n - 1) * alg4StepOps n H.tree H.ranks n
          ≤ n * (3 * (n ^ d * k * n * rMax ^ 3 + n ^ d * n ^ 2)) :=
            (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans (Nat.mul_le_mul_left n (hstep n))
        _ = 3 * ((n * n ^ d * n) * k * rMax ^ 3 + n * (n ^ d * n ^ 2)) := by ring
        _ = 3 * (n ^ (k + 1) * k * rMax ^ 3 + n ^ (k + 2)) := by rw [← hk1, ← hk2]
    have hkm1 : k - 1 = d := rfl
    unfold htdControllabilityOps
    calc compressedReachWhileOps (alg4StepOps n H.tree H.ranks) (htdMultilinearEval H) n 0 0 m B
        ≤ 3 * (m ^ d * k * n * rMax ^ 3 + m ^ d * n ^ 2) +
            3 * (n ^ (k + 1) * k * rMax ^ 3 + n ^ (k + 2)) :=
          hloop.trans (Nat.add_le_add (hstep m) htail)
      _ = 3 * (m ^ (k - 1) * k * n * rMax ^ 3 + m ^ (k - 1) * n ^ 2 +
            n ^ (k + 1) * k * rMax ^ 3 + n ^ (k + 2)) := by rw [hkm1]; ring

/-! ### 5. Intended-domain benchmarks and even-degree sharpness -/

/-- Explicit 4th-order (`d = 3`, cubic drift `ẋ₀ = x₀³ + u`, `ẋ₁ = x₀³ + x₁³`) dynamic tensor on
`Fin 2` that is almost symmetric on its first three modes yet not fully symmetric across all four
modes. -/
def benchNonSymmCubicTensor : CubicOrderTensor 4 2 := fun j ↦
  if j (Fin.last 3) = 0 then
    (if ∀ p : Fin 3, j p.castSucc = 0 then 1 else 0)
  else
    (if ∀ p q : Fin 3, j p.castSucc = j q.castSucc then 1 else 0)

/-- Single-channel control input matrix `B = [1; 0] ∈ ℝ^{2 × 1}`. -/
def benchSingleInputB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0]]

/-- `benchNonSymmCubicTensor` is almost symmetric (`IsAlmostSymmetric`) yet not fully symmetric
(`¬ IsSymmetricTensor`). -/
theorem isAlmostSymmetric_and_not_symm_benchNonSymmCubicTensor :
    IsAlmostSymmetric benchNonSymmCubicTensor ∧ ¬ IsSymmetricTensor benchNonSymmCubicTensor := by
  refine ⟨fun σ idx i ↦ ?_, fun hsym ↦ ?_⟩
  · have h0 : (∀ p : Fin 3, idx (σ p) = 0) ↔ ∀ p : Fin 3, idx p = 0 :=
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
    have heq : (∀ p q : Fin 3, idx (σ p) = idx (σ q)) ↔ ∀ p q : Fin 3, idx p = idx q :=
      ⟨fun h p q ↦ by simpa using h (σ.symm p) (σ.symm q), fun h p q ↦ h (σ p) (σ q)⟩
    simp only [benchNonSymmCubicTensor, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
      h0, heq]
  · have h := hsym (Equiv.swap 0 (Fin.last 3)) ![0, 0, 0, 1]
    let w : Fin 4 → Fin 2 := ![0, 0, 0, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) (Fin.last 3))
    have hL : benchNonSymmCubicTensor w = 0 := by
      have hw3 : w (Fin.last 3) = 0 := by decide
      have hw0 : ¬ ∀ p : Fin 3, w p.castSucc = 0 := by decide
      unfold benchNonSymmCubicTensor
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hw3 hc,
        ite_eq_right_iff.mpr fun hall ↦ absurd hall hw0]
    have hR : benchNonSymmCubicTensor ![0, 0, 0, 1] = 1 := by
      have hv3 : (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.last 3) ≠ 0 := by decide
      have hveq : ∀ p q : Fin 3,
          (![0, 0, 0, 1] : Fin 4 → Fin 2) p.castSucc =
            (![0, 0, 0, 1] : Fin 4 → Fin 2) q.castSucc := by decide
      unfold benchNonSymmCubicTensor
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hv3,
        ite_eq_left_iff.mpr fun hc ↦ absurd hveq hc]
    change benchNonSymmCubicTensor w = benchNonSymmCubicTensor ![0, 0, 0, 1] at h
    linarith

private lemma polyMultilinearEval_e0_apply {d : ℕ} (𝒜 : CubicOrderTensor (d + 1) 2) (i : Fin 2) :
    Dynamics.polyMultilinearEval 𝒜 (fun _ : Fin d ↦ (![1, 0] : Fin 2 → ℝ)) i =
      𝒜 (Fin.snoc (fun _ ↦ 0) i) := by
  rw [Dynamics.polyMultilinearEval_apply, Finset.sum_eq_single (fun _ ↦ 0)]
  · simp
  · intro idx _ hne
    have hex : ∃ p : Fin d, idx p = 1 := by
      by_contra hall; push Not at hall; apply hne; funext p
      have hpne := hall p; rcases hval : idx p with ⟨v, hv⟩; rw [hval] at hpne
      interval_cases v
      · rfl
      · exact absurd rfl hpne
    obtain ⟨p, hp⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rank_controllabilityMatrixFull_eq_two_of_snoc_one {d : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) 2) (h1 : 𝒜 (Fin.snoc (fun _ : Fin d ↦ 0) 1) = 1) :
    (controllabilityMatrixFull 𝒜 benchSingleInputB).rank = 2 := by
  let B := benchSingleInputB
  have hb0 : (![1, 0] : Fin 2 → ℝ) ∈ Dynamics.polyReachableSubmoduleUpTo 𝒜 B 0 :=
    ⟨![1], by ext i; fin_cases i <;> simp [B, benchSingleInputB, Matrix.mulVec, dotProduct]⟩
  have hb0_1 := Dynamics.polyReachableSubmoduleUpTo_mono 𝒜 B (Nat.zero_le 1) hb0
  let w := Dynamics.polyMultilinearEval 𝒜 (fun _ : Fin d ↦ (![1, 0] : Fin 2 → ℝ))
  have hw_mem : w ∈ Dynamics.polyReachableSubmoduleUpTo 𝒜 B 1 :=
    Dynamics.polyMultilinearEval_mem_polyReachableSubmoduleUpTo_succ 𝒜 B fun _ ↦ hb0
  have hw1 : w 1 = 1 := (polyMultilinearEval_e0_apply 𝒜 1).trans h1
  have hW1_top : Dynamics.polyReachableSubmoduleUpTo 𝒜 B 1 = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    have hy : y = (y 0 - y 1 * w 0) • (![1, 0] : Fin 2 → ℝ) + y 1 • w := by
      ext i; fin_cases i <;> simp [hw1]
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0_1) (Submodule.smul_mem _ _ hw_mem)
  rw [Matrix.rank, range_controllabilityMatrixFull_eq]
  change Module.finrank ℝ (Dynamics.polyReachableSubmoduleUpTo 𝒜 B 1) = 2
  rw [hW1_top, finrank_top, Module.finrank_fin_fun]

/-- End-to-end intended-domain verification on `benchNonSymmCubicTensor` (`n = 2`, `k = 4`,
`d = 3`) and `benchSingleInputB`: verifies full controllability-matrix rank `2` and strong
controllability simultaneously across the full tensor, optimal TTD (`controllabilityMatrixTTD` and
`alg3TTDControllability`), and balanced optimal HTD (`controllabilityMatrixHTD` and
`alg4HTDControllability`) representations. -/
theorem benchNonSymmCubic_controllable_all_formats :
    let 𝒜 := benchNonSymmCubicTensor
    let B := benchSingleInputB
    let E := optimalExactTTD (by decide : 1 ≤ 4) (n := fun _ ↦ 2) 𝒜
    let t4 : HTDTree 4 := .branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3))
    have ht4 : t4.IsValid := ⟨by decide, fun p ↦ by fin_cases p <;> simp [t4]⟩
    let H := optimalExactHTD (n := fun _ ↦ 2) 𝒜 ht4
    let _ : NeZero (E.ranks 0) := ⟨by rw [E.rank_zero]; decide⟩
    let _ : NeZero (E.ranks (Fin.last 4)) := ⟨by rw [E.rank_last]; decide⟩
    IsAlmostSymmetric 𝒜 ∧ ¬ IsSymmetricTensor 𝒜 ∧
      (controllabilityMatrixFull 𝒜 B).rank = 2 ∧
      (controllabilityMatrixTTD E.tt B).rank = 2 ∧
      (alg3TTDControllability E.tt B).rank = 2 ∧
      (controllabilityMatrixHTD H B).rank = 2 ∧
      (alg4HTDControllability H B).rank = 2 ∧
      HpdsIsStronglyControllable 𝒜 B ∧
      Dynamics.IsStronglyControllable (ttdHpdsDrift E.tt) B ∧
      Dynamics.IsStronglyControllable (htdHpdsDrift H) B := by
  intro 𝒜 B E t4 ht4 H _ _
  obtain ⟨halm, hnsym⟩ := isAlmostSymmetric_and_not_symm_benchNonSymmCubicTensor
  have hrank_full : (controllabilityMatrixFull 𝒜 B).rank = 2 :=
    rank_controllabilityMatrixFull_eq_two_of_snoc_one 𝒜 (by simp [𝒜, benchNonSymmCubicTensor])
  have heval_E : E.tt.eval = 𝒜 := E.eval_eq
  have halm_E : IsAlmostSymmetric E.tt.eval := heval_E.symm ▸ halm
  have hk_even : Even (3 + 1) := by decide
  have hrank_ttd : (controllabilityMatrixTTD E.tt B).rank = 2 := by
    rw [rank_controllabilityMatrixTTD_eq_full, heval_E, hrank_full]
  have halg3 := alg3_ttd_controllability_iff hk_even E.tt halm_E B
  have hrank_htd : (controllabilityMatrixHTD H B).rank = 2 :=
    (rank_controllabilityMatrixHTD_eq_full H B).trans hrank_full
  have halg4 := alg4_htd_controllability_iff hk_even halm H B
  exact ⟨halm, hnsym, hrank_full, hrank_ttd, halg3.1.trans hrank_ttd, hrank_htd,
    halg4.1.trans hrank_htd, (prop_4_2_controllability hk_even halm B).mpr hrank_full,
    (cor_4_3_ttd_controllability hk_even E.tt halm_E B).mpr hrank_ttd,
    (cor_4_5_htd_controllability hk_even halm H B).mpr hrank_htd⟩

/-- Explicit 3rd-order (`k = 3`, even polynomial degree `d = 2`, `ẋ₀ = u`, `ẋ₁ = x₀²`) symmetric
dynamic tensor on `Fin 2`. -/
def evenDegQuadraticTensor : CubicOrderTensor 3 2 := fun j ↦
  if j (Fin.last 2) = 1 ∧ (∀ p : Fin 2, j p.castSucc = 0) then 1 else 0

/-- **Sharpness of the even-order (`Odd d`) hypothesis**: for `k = 3` (`d = 2`) on `ℝ²`,
`evenDegQuadraticTensor` is almost symmetric and its controllability matrix with
`benchSingleInputB` achieves full rank `2`, yet the HPDS is **not** strongly controllable because
`ẋ₁ = x₀² ≥ 0` prevents steering `![0, 0]` to `![0, -1]`. -/
theorem even_degree_full_rank_not_stronglyControllable :
    let 𝒜 := evenDegQuadraticTensor
    let B := benchSingleInputB
    IsAlmostSymmetric 𝒜 ∧
      (controllabilityMatrixFull 𝒜 B).rank = 2 ∧
      ¬ HpdsIsStronglyControllable 𝒜 B := by
  intro 𝒜 B
  have halm : IsAlmostSymmetric 𝒜 := fun σ idx i ↦ by
    have h0 : (∀ p : Fin 2, idx (σ p) = 0) ↔ ∀ p : Fin 2, idx p = 0 :=
      ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
    simp only [𝒜, evenDegQuadraticTensor, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, h0]
  have h1_snoc : 𝒜 (Fin.snoc (fun _ : Fin 2 ↦ 0) 1) = 1 := by
    dsimp only [𝒜, evenDegQuadraticTensor]; rw [Fin.snoc_last]; simp [Fin.snoc_castSucc]
  have hrank : (controllabilityMatrixFull 𝒜 B).rank = 2 :=
    rank_controllabilityMatrixFull_eq_two_of_snoc_one 𝒜 h1_snoc
  refine ⟨halm, hrank, fun hctrl ↦ ?_⟩
  obtain ⟨x, u, htraj, hx0, hx1⟩ := hctrl ![0, 0] ![0, -1] zero_lt_one
  have hx1_cont : ContinuousOn (fun t : ℝ ↦ x t 1) (Set.Icc 0 1) :=
    (continuous_apply 1).comp_continuousOn htraj.continuousOn_state
  have hx1_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun s ↦ x s 1) ((x t 0) ^ 2) (interior (Set.Icc 0 1)) t := by
    intro t ht
    have hd_vec := (htraj.hasDerivWithinAt (interior_subset ht)).mono interior_subset
    let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    refine (proj1.hasFDerivAt.comp_hasDerivWithinAt t hd_vec).congr_deriv ?_
    change hpdsDrift 𝒜 (x t) 1 + (B *ᵥ u t) 1 = (x t 0) ^ 2
    have hBu : (B *ᵥ u t) 1 = 0 := by simp [B, benchSingleInputB, Matrix.mulVec, dotProduct]
    have hhp : hpdsDrift 𝒜 (x t) 1 = (x t 0) ^ 2 := by
      rw [hpdsDrift_def, hpdsMultilinear_apply, Finset.sum_eq_single (fun _ ↦ 0)]
      · rw [h1_snoc, one_mul, Fin.prod_univ_two, sq]
      · intro idx _ hne
        have hnot : ¬ ∀ p : Fin 2, idx p = 0 := fun hall ↦ hne (funext hall)
        have hzero : 𝒜 (Fin.snoc idx 1) = 0 := by
          dsimp only [𝒜, evenDegQuadraticTensor]; rw [Fin.snoc_last]
          simp only [Fin.snoc_castSucc, true_and, hnot, ite_false]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hhp, hBu, add_zero]
  have hmono : MonotoneOn (fun s ↦ x s 1) (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hx1_cont hx1_deriv
      (fun t _ ↦ sq_nonneg (x t 0))
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hv0 : x 0 1 = 0 := by rw [hx0]; simp
  have hv1 : x 1 1 = -1 := by rw [hx1]; simp
  linarith

end Papers.arxiv_2503_17774
