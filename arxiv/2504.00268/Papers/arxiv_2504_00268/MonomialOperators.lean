module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul

/-!
# Homogeneous Monomial Vectors and Matrix Differential/Shift Operators

Formalizes the homogeneous bivariate monomial vectors $\Lambda_k(U, V)$, differentiation matrices
$R_k, L_k$, shift matrices $\widehat{S}_{k,p}, \widecheck{S}_{k,p}$, and composition operators
$\mathcal{P}_k(A), \mathcal{R}_2(A, B)$ used in `arXiv:2504.00268`.

## Main declarations

* `Papers.arxiv_2504_00268.monomialVec`: homogeneous degree-$k$ monomial vector
  $\Lambda_k(U, V) = (U^k, U^{k-1}V, \ldots, V^k)^T$.
* `Papers.arxiv_2504_00268.diffMatU`, `Papers.arxiv_2504_00268.diffMatV`: differentiation
  matrices $R_k, L_k \in \mathcal{M}_{(k+1) \times k}(\mathbb{R})$ and trajectory derivative
  identity `hasDerivAt_monomialVec`.
* `Papers.arxiv_2504_00268.shiftUp`, `Papers.arxiv_2504_00268.shiftDown`: shift matrices
  $\widehat{S}_{k,p}, \widecheck{S}_{k,p}$ and monomial multiplication identities
  `pow_smul_monomialVec_left` and `pow_smul_monomialVec_right`.
* `Papers.arxiv_2504_00268.linMonomialMat`, `Papers.arxiv_2504_00268.quadCrossMat`:
  linear transformation matrices $\mathcal{P}_k(A)$ and quadratic cross-term matrix
  $\mathcal{R}_2(A, B)$, with `linMonomialMat_mulVec_monomialVec` and asymptotic expansions
  `monomialVec_two_add_quad_isBigO` and `monomialVec_three_add_isBigO`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 1 (`\label{varsigma10}`), Section 1.1 (`\label{dotLambda}`, `\label{UpLamk}`,
    `\label{VpLamk}`): `monomialVec`, `diffMatU`, `diffMatV`, `hasDerivAt_monomialVec`,
    `shiftUp`, `shiftDown`, `pow_smul_monomialVec_left`, `pow_smul_monomialVec_right`.
  - Section 1.1 (`\label{psinvH}`): `linMonomialMat`, `quadCrossMat`,
    `linMonomialMat_mulVec_monomialVec`, `monomialVec_two_add_quad_isBigO`,
    `monomialVec_three_add_isBigO`.
-/

public section

open Asymptotics Filter Matrix Topology

namespace Papers.arxiv_2504_00268

/-! ### 1. Homogeneous Monomial Vectors $\Lambda_k(U, V)$ -/

/-- The homogeneous degree-`k` bivariate monomial vector
$\Lambda_k(U, V) = (U^k, U^{k-1}V, \ldots, UV^{k-1}, V^k)^T \in \mathbb{R}^{k+1}$. -/
@[expose] def monomialVec (k : ℕ) (U V : ℝ) : Fin (k + 1) → ℝ :=
  fun r ↦ U ^ (k - r.val) * V ^ r.val

theorem monomialVec_def (k : ℕ) (U V : ℝ) :
    monomialVec k U V = fun r ↦ U ^ (k - r.val) * V ^ r.val := rfl

@[simp] theorem monomialVec_apply (k : ℕ) (U V : ℝ) (r : Fin (k + 1)) :
    monomialVec k U V r = U ^ (k - r.val) * V ^ r.val := rfl

@[simp] theorem monomialVec_zero (U V : ℝ) :
    monomialVec 0 U V = fun _ ↦ 1 := by
  ext r; simp

theorem monomialVec_one_zero (U V : ℝ) :
    monomialVec 1 U V 0 = U := by
  simp

theorem monomialVec_one_one (U V : ℝ) :
    monomialVec 1 U V 1 = V := by
  simp

/-- Scaling homogeneity $\Lambda_k(c U, c V) = c^k \Lambda_k(U, V)$. -/
theorem monomialVec_smul (k : ℕ) (c U V : ℝ) :
    monomialVec k (c * U) (c * V) = (c ^ k) • monomialVec k U V := by
  ext r
  simp only [monomialVec_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hsub : k - r.val + r.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
  calc (c ^ (k - r.val) * U ^ (k - r.val)) * (c ^ r.val * V ^ r.val)
      = (c ^ (k - r.val) * c ^ r.val) * (U ^ (k - r.val) * V ^ r.val) := by ring
    _ = c ^ (k - r.val + r.val) * (U ^ (k - r.val) * V ^ r.val) := by rw [← pow_add]
    _ = c ^ k * (U ^ (k - r.val) * V ^ r.val) := by rw [hsub]

/-- Sup-norm bound `‖monomialVec k U V‖ ≤ ‖Y‖ ^ k` where `Y = ![U, V]`. -/
theorem norm_monomialVec_le (k : ℕ) (Y : Fin 2 → ℝ) :
    ‖monomialVec k (Y 0) (Y 1)‖ ≤ ‖Y‖ ^ k := by
  rw [pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg Y) k)]
  intro r
  rw [monomialVec_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h0 : |Y 0| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm Y 0
  have h1 : |Y 1| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm Y 1
  have hsub : k - r.val + r.val = k := Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
  calc |Y 0| ^ (k - r.val) * |Y 1| ^ r.val
      ≤ ‖Y‖ ^ (k - r.val) * ‖Y‖ ^ r.val :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 _) (pow_le_pow_left₀ (abs_nonneg _) h1 _)
          (pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖Y‖ ^ (k - r.val + r.val) := (pow_add _ _ _).symm
    _ = ‖Y‖ ^ k := by rw [hsub]

/-- Smoothness of $Y \mapsto \Lambda_k(Y_0, Y_1)$ of class $C^\infty$. -/
theorem contDiff_monomialVec (k : ℕ) :
    ContDiff ℝ ⊤ (fun Y : Fin 2 → ℝ ↦ monomialVec k (Y 0) (Y 1)) := by
  rw [contDiff_pi]
  intro r
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).pow
    (k - r.val)).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).pow r.val)

/-! ### 2. Differentiation Matrices $R_k, L_k$ and Trajectory Derivatives -/

/-- Differentiation matrix $R_k \in \mathcal{M}_{(k+1) \times k}(\mathbb{R})$ with
$(R_k)_{r, c} = (k - c)\delta_{r, c}$. -/
@[expose] def diffMatU (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun r c ↦ if r.val = c.val then ((k - c.val : ℕ) : ℝ) else 0

theorem diffMatU_def (k : ℕ) :
    diffMatU k = Matrix.of fun r c ↦ if r.val = c.val then ((k - c.val : ℕ) : ℝ) else 0 := rfl

@[simp] theorem diffMatU_apply (k : ℕ) (r : Fin (k + 1)) (c : Fin k) :
    diffMatU k r c = if r.val = c.val then ((k - c.val : ℕ) : ℝ) else 0 := rfl

/-- Differentiation matrix $L_k \in \mathcal{M}_{(k+1) \times k}(\mathbb{R})$ with
$(L_k)_{r, c} = (c + 1)\delta_{r, c + 1}$. -/
@[expose] def diffMatV (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun r c ↦ if r.val = c.val + 1 then ((c.val + 1 : ℕ) : ℝ) else 0

theorem diffMatV_def (k : ℕ) :
    diffMatV k = Matrix.of fun r c ↦ if r.val = c.val + 1 then ((c.val + 1 : ℕ) : ℝ) else 0 := rfl

@[simp] theorem diffMatV_apply (k : ℕ) (r : Fin (k + 1)) (c : Fin k) :
    diffMatV k r c = if r.val = c.val + 1 then ((c.val + 1 : ℕ) : ℝ) else 0 := rfl

/-- Coordinate action of $R_{k+1} \Lambda_k(U, V)$. -/
theorem diffMatU_mulVec_monomialVec (k : ℕ) (U V : ℝ) (r : Fin (k + 2)) :
    (diffMatU (k + 1)).mulVec (monomialVec k U V) r =
      if r.val < k + 1 then
        ((k + 1 - r.val : ℕ) : ℝ) * U ^ (k - r.val) * V ^ r.val
      else 0 := by
  simp only [mulVec, dotProduct, diffMatU_apply, monomialVec_apply, ite_mul, zero_mul]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
    · simp [mul_assoc]
    · intro c _ hc
      have hne : r.val ≠ c.val := fun h ↦ hc (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro c _
    have hne : r.val ≠ c.val := fun h ↦ hr (h ▸ c.isLt)
    simp [hne]

/-- Coordinate action of $L_{k+1} \Lambda_k(U, V)$. -/
theorem diffMatV_mulVec_monomialVec (k : ℕ) (U V : ℝ) (r : Fin (k + 2)) :
    (diffMatV (k + 1)).mulVec (monomialVec k U V) r =
      if 0 < r.val then
        (r.val : ℝ) * U ^ (k + 1 - r.val) * V ^ (r.val - 1)
      else 0 := by
  simp only [mulVec, dotProduct, diffMatV_apply, monomialVec_apply, ite_mul, zero_mul]
  split_ifs with hr
  · have hc_lt : r.val - 1 < k + 1 := Nat.sub_lt_right_of_lt_add hr r.isLt
    rw [Finset.sum_eq_single ⟨r.val - 1, hc_lt⟩]
    · dsimp only
      split_ifs with h1
      · have h2 : k - (r.val - 1) = k + 1 - r.val := by omega
        rw [h2, ← h1]
        ring
      · omega
    · intro c _ hc
      have hne : r.val ≠ c.val + 1 := fun h ↦ hc (Fin.ext (show c.val = r.val - 1 by omega))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro c _
    have hne : r.val ≠ c.val + 1 := by omega
    simp [hne]

/-- Euler homogeneity identity $U R_{k+1} \Lambda_k(U, V) + V L_{k+1} \Lambda_k(U, V) =
(k + 1) \Lambda_{k+1}(U, V)$. -/
theorem euler_diffMat_monomialVec (k : ℕ) (U V : ℝ) :
    U • (diffMatU (k + 1)).mulVec (monomialVec k U V) +
      V • (diffMatV (k + 1)).mulVec (monomialVec k U V) =
      ((k + 1 : ℕ) : ℝ) • monomialVec (k + 1) U V := by
  ext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diffMatU_mulVec_monomialVec,
    diffMatV_mulVec_monomialVec, monomialVec_apply]
  by_cases hr0 : r.val = 0
  · simp [hr0, pow_succ', mul_left_comm]
  · by_cases hr_top : r.val = k + 1
    · simp [hr_top, pow_succ', mul_left_comm]
    · have hr_lt : r.val < k + 1 := by omega
      have hr_pos : 0 < r.val := by omega
      simp only [hr_lt, hr_pos, ↓reduceIte]
      have hU : U * (U ^ (k - r.val)) = U ^ (k + 1 - r.val) := by
        have : k + 1 - r.val = (k - r.val) + 1 := by omega
        rw [this, pow_succ']
      have hV : V * (V ^ (r.val - 1)) = V ^ r.val := by
        have : r.val = (r.val - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      have hcoeff : ((k + 1 - r.val : ℕ) : ℝ) + (r.val : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
      calc U * (((k + 1 - r.val : ℕ) : ℝ) * U ^ (k - r.val) * V ^ r.val) +
            V * ((r.val : ℝ) * U ^ (k + 1 - r.val) * V ^ (r.val - 1))
          = ((k + 1 - r.val : ℕ) : ℝ) * (U * U ^ (k - r.val)) * V ^ r.val +
              (r.val : ℝ) * U ^ (k + 1 - r.val) * (V * V ^ (r.val - 1)) := by ring
        _ = (((k + 1 - r.val : ℕ) : ℝ) + (r.val : ℝ)) *
              (U ^ (k + 1 - r.val) * V ^ r.val) := by rw [hU, hV]; ring
        _ = ((k + 1 : ℕ) : ℝ) * (U ^ (k + 1 - r.val) * V ^ r.val) := by rw [hcoeff]

/-- Chain rule for $\Lambda_{k+1}(U(t), V(t))$ along differentiable trajectories
(`\label{dotLambda}`):
$\frac{d}{dt}\Lambda_{k+1}(U, V) = (\dot{U} R_{k+1} + \dot{V} L_{k+1}) \Lambda_k(U, V)$. -/
theorem hasDerivAt_monomialVec (k : ℕ) {U V : ℝ → ℝ} {U' V' t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ monomialVec (k + 1) (U s) (V s))
      (U' • (diffMatU (k + 1)).mulVec (monomialVec k (U t) (V t)) +
        V' • (diffMatV (k + 1)).mulVec (monomialVec k (U t) (V t))) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s r ↦ monomialVec (k + 1) (U s) (V s) r)
      (ContinuousLinearMap.pi fun r : Fin (k + 2) ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          ((U' • (diffMatU (k + 1)).mulVec (monomialVec k (U t) (V t)) +
            V' • (diffMatV (k + 1)).mulVec (monomialVec k (U t) (V t))) r)) t := by
    rw [hasFDerivAt_pi]
    intro r
    have h1 : HasDerivAt (fun s ↦ U s ^ (k + 1 - r.val))
        (((k + 1 - r.val : ℕ) : ℝ) * U t ^ (k + 1 - r.val - 1) * U') t :=
      hU.pow (k + 1 - r.val)
    have h2 : HasDerivAt (fun s ↦ V s ^ r.val)
        ((r.val : ℝ) * V t ^ (r.val - 1) * V') t :=
      hV.pow r.val
    refine ((h1.mul h2).congr_deriv ?_).hasFDerivAt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diffMatU_mulVec_monomialVec,
      diffMatV_mulVec_monomialVec]
    split_ifs with hr_lt hr_pos hr_pos'
    · have hsub : k + 1 - r.val - 1 = k - r.val := by omega
      rw [hsub]; ring
    · have hr0 : r.val = 0 := by omega
      simp [hr0]; ring
    · have hr_top : r.val = k + 1 := by omega
      simp [hr_top]; ring
    · omega
  refine hpi.congr_fderiv ?_
  ext s
  simp

/-- Fréchet derivative action of $Y \mapsto \Lambda_{k+1}(Y_0, Y_1)$ on `w : Fin 2 → ℝ`. -/
theorem fderiv_monomialVec_apply (k : ℕ) (Y w : Fin 2 → ℝ) :
    fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec (k + 1) (p 0) (p 1)) Y w =
      w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (Y 0) (Y 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (Y 0) (Y 1)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ monomialVec (k + 1) ((Y + s • w) 0) ((Y + s • w) 1))
      (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (Y 0) (Y 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (Y 0) (Y 1))) (0 : ℝ) := by
    have hU : HasDerivAt (fun s : ℝ ↦ (Y + s • w) 0) (w 0) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w 0)).const_add (Y 0)
    have hV : HasDerivAt (fun s : ℝ ↦ (Y + s • w) 1) (w 1) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w 1)).const_add (Y 1)
    simpa using hasDerivAt_monomialVec k hU hV
  have hf := ((contDiff_monomialVec (k + 1)).differentiable (by simp) Y).hasFDerivAt
  have hf0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ monomialVec (k + 1) (p 0) (p 1))
      (fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec (k + 1) (p 0) (p 1)) Y) (Y + (0 : ℝ) • w) := by
    simpa using hf
  have hline : HasDerivAt (fun s : ℝ ↦ Y + s • w) w (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add Y
  have hcomp := hf0.comp (0 : ℝ) hline
  have heq := DFunLike.congr_fun (hcomp.unique hd).symm 1
  simpa using heq.symm

/-! ### 3. Shift Matrices $\widehat{S}_{k,p}, \widecheck{S}_{k,p}$ -/

/-- Upper shift matrix $\widehat{S}_{k,p} = (\mathbf{I}_{k+1} \;\; \mathbf{0}_{(k+1) \times p})
\in \mathcal{M}_{(k+1) \times (k+p+1)}(\mathbb{R})$. -/
@[expose] def shiftUp (k p : ℕ) : Matrix (Fin (k + 1)) (Fin (k + p + 1)) ℝ :=
  Matrix.of fun r c ↦ if c.val = r.val then 1 else 0

theorem shiftUp_def (k p : ℕ) :
    shiftUp k p = Matrix.of fun r c ↦ if c.val = r.val then 1 else 0 := rfl

@[simp] theorem shiftUp_apply (k p : ℕ) (r : Fin (k + 1)) (c : Fin (k + p + 1)) :
    shiftUp k p r c = if c.val = r.val then 1 else 0 := rfl

/-- Lower shift matrix $\widecheck{S}_{k,p} = (\mathbf{0}_{(k+1) \times p} \;\; \mathbf{I}_{k+1})
\in \mathcal{M}_{(k+1) \times (k+p+1)}(\mathbb{R})$. -/
@[expose] def shiftDown (k p : ℕ) : Matrix (Fin (k + 1)) (Fin (k + p + 1)) ℝ :=
  Matrix.of fun r c ↦ if c.val = p + r.val then 1 else 0

theorem shiftDown_def (k p : ℕ) :
    shiftDown k p = Matrix.of fun r c ↦ if c.val = p + r.val then 1 else 0 := rfl

@[simp] theorem shiftDown_apply (k p : ℕ) (r : Fin (k + 1)) (c : Fin (k + p + 1)) :
    shiftDown k p r c = if c.val = p + r.val then 1 else 0 := rfl

/-- Multiplication by $U^p$ via $\widehat{S}_{k,p}$ (`\label{UpLamk}`):
$U^p \Lambda_k(U, V) = \widehat{S}_{k,p} \Lambda_{k+p}(U, V)$. -/
theorem pow_smul_monomialVec_left (k p : ℕ) (U V : ℝ) :
    U ^ p • monomialVec k U V = (shiftUp k p).mulVec (monomialVec (k + p) U V) := by
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, monomialVec_apply, mulVec, dotProduct, shiftUp_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨r.val, by omega⟩]
  · simp only [↓reduceIte]
    have hsub : k + p - r.val = p + (k - r.val) := by omega
    rw [hsub, pow_add, mul_assoc]
  · intro c _ hc
    have hne : c.val ≠ r.val := fun h ↦ hc (Fin.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Multiplication by $V^p$ via $\widecheck{S}_{k,p}$ (`\label{VpLamk}`):
$V^p \Lambda_k(U, V) = \widecheck{S}_{k,p} \Lambda_{k+p}(U, V)$. -/
theorem pow_smul_monomialVec_right (k p : ℕ) (U V : ℝ) :
    V ^ p • monomialVec k U V = (shiftDown k p).mulVec (monomialVec (k + p) U V) := by
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, monomialVec_apply, mulVec, dotProduct, shiftDown_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨p + r.val, by omega⟩]
  · simp only [↓reduceIte]
    have hsub : k + p - (p + r.val) = k - r.val := by omega
    rw [hsub, pow_add]
    ring
  · intro c _ hc
    have hne : c.val ≠ p + r.val := fun h ↦ hc (Fin.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-! ### 4. Linear Composition Matrices $\mathcal{P}_k(A)$ and Quadratic Cross Term
$\mathcal{R}_2(A, B)$ -/

/-- Recursive matrix $\mathcal{P}_k(A) \in \mathcal{M}_{(k+1) \times (k+1)}(\mathbb{R})$ satisfying
$\Lambda_k(A Y) = \mathcal{P}_k(A) \Lambda_k(Y)$ (`\label{psinvH}`). -/
@[expose] noncomputable def linMonomialMat :
    (k : ℕ) → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ
  | 0, _ => 1
  | 1, A => A
  | k + 2, A =>
      ((k + 2 : ℕ) : ℝ)⁻¹ •
        (diffMatU (k + 2) * linMonomialMat (k + 1) A *
            (A 0 0 • shiftUp (k + 1) 1 + A 0 1 • shiftDown (k + 1) 1) +
          diffMatV (k + 2) * linMonomialMat (k + 1) A *
            (A 1 0 • shiftUp (k + 1) 1 + A 1 1 • shiftDown (k + 1) 1))

@[simp] theorem linMonomialMat_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    linMonomialMat 0 A = 1 := rfl

@[simp] theorem linMonomialMat_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    linMonomialMat 1 A = A := rfl

/-- Quadratic cross-term matrix $\mathcal{R}_2(A, B) \in \mathcal{M}_{3 \times 4}(\mathbb{R})$
capturing the degree-$3$ interaction in $\Lambda_2(A Y + B \Lambda_2(Y))$ (`\label{psinvH}`). -/
@[expose] def quadCrossMat (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 4) ℝ :=
  diffMatU 2 * B * (A 0 0 • shiftUp 2 1 + A 0 1 • shiftDown 2 1) +
    diffMatV 2 * B * (A 1 0 • shiftUp 2 1 + A 1 1 • shiftDown 2 1)

theorem quadCrossMat_def (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ) :
    quadCrossMat A B =
      diffMatU 2 * B * (A 0 0 • shiftUp 2 1 + A 0 1 • shiftDown 2 1) +
        diffMatV 2 * B * (A 1 0 • shiftUp 2 1 + A 1 1 • shiftDown 2 1) := rfl

private lemma shiftRow_mulVec_monomialVec (k : ℕ) (a b : ℝ) (Y : Fin 2 → ℝ) :
    (a • shiftUp k 1 + b • shiftDown k 1).mulVec (monomialVec (k + 1) (Y 0) (Y 1)) =
      (a * Y 0 + b * Y 1) • monomialVec k (Y 0) (Y 1) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, ← pow_smul_monomialVec_left k 1 (Y 0) (Y 1),
    ← pow_smul_monomialVec_right k 1 (Y 0) (Y 1), pow_one, pow_one, add_smul, smul_smul, smul_smul]

/-- Fundamental covariance identity $\mathcal{P}_k(A) \Lambda_k(Y) = \Lambda_k(A Y)$. -/
theorem linMonomialMat_mulVec_monomialVec :
    ∀ (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ),
      (linMonomialMat k A).mulVec (monomialVec k (Y 0) (Y 1)) =
        monomialVec k ((A.mulVec Y) 0) ((A.mulVec Y) 1)
  | 0, _, _ => by simp
  | 1, A, Y => by
      ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | k + 2, A, Y => by
      have ih := linMonomialMat_mulVec_monomialVec (k + 1) A Y
      have hAY0 : (A.mulVec Y) 0 = A 0 0 * Y 0 + A 0 1 * Y 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hAY1 : (A.mulVec Y) 1 = A 1 0 * Y 0 + A 1 1 * Y 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hs0 : (A 0 0 • shiftUp (k + 1) 1 + A 0 1 • shiftDown (k + 1) 1).mulVec
          (monomialVec (k + 2) (Y 0) (Y 1)) =
          (A.mulVec Y) 0 • monomialVec (k + 1) (Y 0) (Y 1) := by
        rw [shiftRow_mulVec_monomialVec, hAY0]
      have hs1 : (A 1 0 • shiftUp (k + 1) 1 + A 1 1 • shiftDown (k + 1) 1).mulVec
          (monomialVec (k + 2) (Y 0) (Y 1)) =
          (A.mulVec Y) 1 • monomialVec (k + 1) (Y 0) (Y 1) := by
        rw [shiftRow_mulVec_monomialVec, hAY1]
      rw [linMonomialMat, smul_mulVec, add_mulVec]
      simp only [← Matrix.mulVec_mulVec, hs0, hs1, mulVec_smul, ih]
      rw [euler_diffMat_monomialVec (k + 1) ((A.mulVec Y) 0) ((A.mulVec Y) 1), smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]

/-- Exact action of $\mathcal{R}_2(A, B)$ on $\Lambda_3(Y)$:
$\mathcal{R}_2(A, B)\Lambda_3(Y) = (A Y)_0 R_2 (B \Lambda_2(Y)) + (A Y)_1 L_2 (B \Lambda_2(Y))$. -/
theorem quadCrossMat_mulVec_monomialVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 3) ℝ) (Y : Fin 2 → ℝ) :
    (quadCrossMat A B).mulVec (monomialVec 3 (Y 0) (Y 1)) =
      (A.mulVec Y) 0 • (diffMatU 2).mulVec (B.mulVec (monomialVec 2 (Y 0) (Y 1))) +
        (A.mulVec Y) 1 • (diffMatV 2).mulVec (B.mulVec (monomialVec 2 (Y 0) (Y 1))) := by
  have hAY0 : (A.mulVec Y) 0 = A 0 0 * Y 0 + A 0 1 * Y 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAY1 : (A.mulVec Y) 1 = A 1 0 * Y 0 + A 1 1 * Y 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [quadCrossMat, add_mulVec]
  simp only [← Matrix.mulVec_mulVec, shiftRow_mulVec_monomialVec, hAY0, hAY1, mulVec_smul]

private lemma norm_matrix_mulVec_le {m : ℕ} (M : Matrix (Fin 2) (Fin m) ℝ) (x : Fin m → ℝ) :
    ‖M.mulVec x‖ ≤ (∑ j : Fin m, (|M 0 j| + |M 1 j|)) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin m, M i j * x j|
      ≤ ∑ j : Fin m, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, (|M 0 j| + |M 1 j|) * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hx : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
        have hM : |M i j| ≤ |M 0 j| + |M 1 j| := by
          fin_cases i
          · exact le_add_of_nonneg_right (abs_nonneg _)
          · exact le_add_of_nonneg_left (abs_nonneg _)
        exact mul_le_mul hM hx (abs_nonneg _) (by positivity)
    _ = (∑ j : Fin m, (|M 0 j| + |M 1 j|)) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Cubic expansion of $\Lambda_2(A Y + B \Lambda_2(Y) + W(Y))$ when $W(Y) = \mathcal{O}(\|Y\|^3)$:
$\Lambda_2(A Y + B \Lambda_2(Y) + W(Y)) = \mathcal{P}_2(A)\Lambda_2(Y) +
\mathcal{R}_2(A, B)\Lambda_3(Y) + \mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem monomialVec_two_add_quad_isBigO (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 3) ℝ) {W : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hW : W =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 3) :
    (fun Y ↦
      let X := A.mulVec Y + B.mulVec (monomialVec 2 (Y 0) (Y 1)) + W Y
      monomialVec 2 (X 0) (X 1) -
        ((linMonomialMat 2 A).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat A B).mulVec (monomialVec 3 (Y 0) (Y 1)))) =O[𝓝 0]
      fun Y ↦ ‖Y‖ ^ 4 := by
  obtain ⟨CW, hCW⟩ := hW.bound
  rw [Metric.eventually_nhds_iff] at hCW
  obtain ⟨δ, hδ, hCW_ball⟩ := hCW
  let CA : ℝ := ∑ j : Fin 2, (|A 0 j| + |A 1 j|)
  let CB : ℝ := ∑ j : Fin 3, (|B 0 j| + |B 1 j|)
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun _ _ ↦ by positivity
  let K : ℝ := 2 * CA * max 0 CW + CB ^ 2 + 2 * CB * max 0 CW + (max 0 CW) ^ 2
  refine IsBigO.of_bound K ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun Y hY ↦ ?_⟩
  rw [dist_zero_right] at hY
  have hYδ : dist Y 0 < δ := by
    rw [dist_zero_right]; exact hY.trans_le (min_le_left _ _)
  have hY1 : ‖Y‖ ≤ 1 := (hY.trans_le (min_le_right _ _)).le
  have hWY : ‖W Y‖ ≤ max 0 CW * ‖Y‖ ^ 3 := by
    have h1 := hCW_ball hYδ
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) 3)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg (norm_nonneg Y) 3))
  set u := A.mulVec Y
  set q := B.mulVec (monomialVec 2 (Y 0) (Y 1))
  set w := W Y
  have hq_le : ‖q‖ ≤ CB * ‖Y‖ ^ 2 :=
    (norm_matrix_mulVec_le B _).trans
      (mul_le_mul_of_nonneg_left (norm_monomialVec_le 2 Y) hCB0)
  have hrew :
      monomialVec 2 ((u + q + w) 0) ((u + q + w) 1) -
        ((linMonomialMat 2 A).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat A B).mulVec (monomialVec 3 (Y 0) (Y 1))) =
      fun r : Fin 3 ↦
        match r with
        | 0 => 2 * u 0 * w 0 + q 0 ^ 2 + 2 * q 0 * w 0 + w 0 ^ 2
        | 1 => u 0 * w 1 + u 1 * w 0 + q 0 * q 1 + q 0 * w 1 + q 1 * w 0 + w 0 * w 1
        | 2 => 2 * u 1 * w 1 + q 1 ^ 2 + 2 * q 1 * w 1 + w 1 ^ 2 := by
    rw [linMonomialMat_mulVec_monomialVec 2 A Y, quadCrossMat_mulVec_monomialVec A B Y]
    ext r
    fin_cases r <;>
      · dsimp only [u, q]
        simp [monomialVec_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three, diffMatU_apply, diffMatV_apply]
        ring
  rw [hrew, pi_norm_le_iff_of_nonneg (by positivity)]
  have hu0 : |u 0| ≤ CA * ‖Y‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0) (norm_matrix_mulVec_le A Y)
  have hu1 : |u 1| ≤ CA * ‖Y‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1) (norm_matrix_mulVec_le A Y)
  have hq0 : |q 0| ≤ CB * ‖Y‖ ^ 2 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q 0) hq_le
  have hq1 : |q 1| ≤ CB * ‖Y‖ ^ 2 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q 1) hq_le
  have hw0 : |w 0| ≤ max 0 CW * ‖Y‖ ^ 3 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 0) hWY
  have hw1 : |w 1| ≤ max 0 CW * ‖Y‖ ^ 3 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 1) hWY
  have hY5 : ‖Y‖ ^ 5 ≤ ‖Y‖ ^ 4 := by
    calc ‖Y‖ ^ 5 = ‖Y‖ ^ 4 * ‖Y‖ := by ring
      _ ≤ ‖Y‖ ^ 4 * 1 := mul_le_mul_of_nonneg_left hY1 (pow_nonneg (norm_nonneg Y) 4)
      _ = ‖Y‖ ^ 4 := mul_one _
  have hY6 : ‖Y‖ ^ 6 ≤ ‖Y‖ ^ 4 := by
    calc ‖Y‖ ^ 6 = ‖Y‖ ^ 5 * ‖Y‖ := by ring
      _ ≤ ‖Y‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hY1 (pow_nonneg (norm_nonneg Y) 5)
      _ = ‖Y‖ ^ 5 := mul_one _
      _ ≤ ‖Y‖ ^ 4 := hY5
  have hpair (a1 a2 b1 b2 c1 c2 : ℝ)
      (ha1 : |a1| ≤ CA * ‖Y‖) (ha2 : |a2| ≤ CA * ‖Y‖)
      (hb1 : |b1| ≤ CB * ‖Y‖ ^ 2) (hb2 : |b2| ≤ CB * ‖Y‖ ^ 2)
      (hc1 : |c1| ≤ max 0 CW * ‖Y‖ ^ 3) (hc2 : |c2| ≤ max 0 CW * ‖Y‖ ^ 3) :
      |a1 * c2 + a2 * c1 + b1 * b2 + b1 * c2 + b2 * c1 + c1 * c2| ≤
        K * ‖Y‖ ^ 4 := by
    have h1 : |a1 * c2| ≤ CA * max 0 CW * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      exact (mul_le_mul ha1 hc2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |a2 * c1| ≤ CA * max 0 CW * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      exact (mul_le_mul ha2 hc1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |b1 * b2| ≤ CB ^ 2 * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h4 : |b1 * c2| ≤ CB * max 0 CW * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      calc |b1| * |c2| ≤ (CB * ‖Y‖ ^ 2) * (max 0 CW * ‖Y‖ ^ 3) :=
            mul_le_mul hb1 hc2 (abs_nonneg _) (by positivity)
        _ = CB * max 0 CW * ‖Y‖ ^ 5 := by ring
        _ ≤ CB * max 0 CW * ‖Y‖ ^ 4 := mul_le_mul_of_nonneg_left hY5 (by positivity)
    have h5 : |b2 * c1| ≤ CB * max 0 CW * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      calc |b2| * |c1| ≤ (CB * ‖Y‖ ^ 2) * (max 0 CW * ‖Y‖ ^ 3) :=
            mul_le_mul hb2 hc1 (abs_nonneg _) (by positivity)
        _ = CB * max 0 CW * ‖Y‖ ^ 5 := by ring
        _ ≤ CB * max 0 CW * ‖Y‖ ^ 4 := mul_le_mul_of_nonneg_left hY5 (by positivity)
    have h6 : |c1 * c2| ≤ (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := by
      rw [abs_mul]
      calc |c1| * |c2| ≤ (max 0 CW * ‖Y‖ ^ 3) * (max 0 CW * ‖Y‖ ^ 3) :=
            mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)
        _ = (max 0 CW) ^ 2 * ‖Y‖ ^ 6 := by ring
        _ ≤ (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := mul_le_mul_of_nonneg_left hY6 (by positivity)
    calc |a1 * c2 + a2 * c1 + b1 * b2 + b1 * c2 + b2 * c1 + c1 * c2|
        ≤ |a1 * c2| + |a2 * c1| + |b1 * b2| + |b1 * c2| + |b2 * c1| + |c1 * c2| := by
          linarith [abs_add_le (a1 * c2 + a2 * c1 + b1 * b2 + b1 * c2 + b2 * c1) (c1 * c2),
            abs_add_le (a1 * c2 + a2 * c1 + b1 * b2 + b1 * c2) (b2 * c1),
            abs_add_le (a1 * c2 + a2 * c1 + b1 * b2) (b1 * c2),
            abs_add_le (a1 * c2 + a2 * c1) (b1 * b2),
            abs_add_le (a1 * c2) (a2 * c1)]
      _ ≤ K * ‖Y‖ ^ 4 := by dsimp [K]; linarith
  intro r
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) 4)]
  fin_cases r
  · convert hpair (u 0) (u 0) (q 0) (q 0) (w 0) (w 0) hu0 hu0 hq0 hq0 hw0 hw0 using 1
    congr 1; ring
  · exact hpair (u 0) (u 1) (q 0) (q 1) (w 0) (w 1) hu0 hu1 hq0 hq1 hw0 hw1
  · convert hpair (u 1) (u 1) (q 1) (q 1) (w 1) (w 1) hu1 hu1 hq1 hq1 hw1 hw1 using 1
    congr 1; ring

/-- Cubic expansion of $\Lambda_3(A Y + W(Y))$ when $W(Y) = \mathcal{O}(\|Y\|^2)$:
$\Lambda_3(A Y + W(Y)) = \mathcal{P}_3(A)\Lambda_3(Y) + \mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem monomialVec_three_add_isBigO (A : Matrix (Fin 2) (Fin 2) ℝ)
    {W : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hW : W =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 2) :
    (fun Y ↦
      let X := A.mulVec Y + W Y
      monomialVec 3 (X 0) (X 1) - (linMonomialMat 3 A).mulVec (monomialVec 3 (Y 0) (Y 1)))
      =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 4 := by
  obtain ⟨CW, hCW⟩ := hW.bound
  rw [Metric.eventually_nhds_iff] at hCW
  obtain ⟨δ, hδ, hCW_ball⟩ := hCW
  let CA : ℝ := ∑ j : Fin 2, (|A 0 j| + |A 1 j|)
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ by positivity
  let K : ℝ := 3 * CA ^ 2 * max 0 CW + 3 * CA * (max 0 CW) ^ 2 + (max 0 CW) ^ 3
  refine IsBigO.of_bound K ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun Y hY ↦ ?_⟩
  rw [dist_zero_right] at hY
  have hYδ : dist Y 0 < δ := by
    rw [dist_zero_right]; exact hY.trans_le (min_le_left _ _)
  have hY1 : ‖Y‖ ≤ 1 := (hY.trans_le (min_le_right _ _)).le
  have hWY : ‖W Y‖ ≤ max 0 CW * ‖Y‖ ^ 2 := by
    have h1 := hCW_ball hYδ
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) 2)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 CW) (pow_nonneg (norm_nonneg Y) 2))
  set u := A.mulVec Y
  set w := W Y
  have hu0 : |u 0| ≤ CA * ‖Y‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0) (norm_matrix_mulVec_le A Y)
  have hu1 : |u 1| ≤ CA * ‖Y‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1) (norm_matrix_mulVec_le A Y)
  have hw0 : |w 0| ≤ max 0 CW * ‖Y‖ ^ 2 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 0) hWY
  have hw1 : |w 1| ≤ max 0 CW * ‖Y‖ ^ 2 :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 1) hWY
  have hY5 : ‖Y‖ ^ 5 ≤ ‖Y‖ ^ 4 := by
    calc ‖Y‖ ^ 5 = ‖Y‖ ^ 4 * ‖Y‖ := by ring
      _ ≤ ‖Y‖ ^ 4 * 1 := mul_le_mul_of_nonneg_left hY1 (pow_nonneg (norm_nonneg Y) 4)
      _ = ‖Y‖ ^ 4 := mul_one _
  have hY6 : ‖Y‖ ^ 6 ≤ ‖Y‖ ^ 4 := by
    calc ‖Y‖ ^ 6 = ‖Y‖ ^ 5 * ‖Y‖ := by ring
      _ ≤ ‖Y‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hY1 (pow_nonneg (norm_nonneg Y) 5)
      _ = ‖Y‖ ^ 5 := mul_one _
      _ ≤ ‖Y‖ ^ 4 := hY5
  have htriple (a1 a2 a3 b1 b2 b3 : ℝ)
      (ha1 : |a1| ≤ CA * ‖Y‖) (ha2 : |a2| ≤ CA * ‖Y‖) (ha3 : |a3| ≤ CA * ‖Y‖)
      (hb1 : |b1| ≤ max 0 CW * ‖Y‖ ^ 2) (hb2 : |b2| ≤ max 0 CW * ‖Y‖ ^ 2)
      (hb3 : |b3| ≤ max 0 CW * ‖Y‖ ^ 2) :
      |a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3 +
        a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3 + b1 * b2 * b3| ≤ K * ‖Y‖ ^ 4 := by
    have hq (x y z : ℝ) (hx : |x| ≤ CA * ‖Y‖) (hy : |y| ≤ CA * ‖Y‖)
        (hz : |z| ≤ max 0 CW * ‖Y‖ ^ 2) :
        |x * y * z| ≤ CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |x| * |y| * |z| ≤ (CA * ‖Y‖) * (CA * ‖Y‖) * (max 0 CW * ‖Y‖ ^ 2) :=
            mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (by positivity)) hz
              (abs_nonneg _) (by positivity)
        _ = CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 := by ring
    have hl (x y z : ℝ) (hx : |x| ≤ CA * ‖Y‖) (hy : |y| ≤ max 0 CW * ‖Y‖ ^ 2)
        (hz : |z| ≤ max 0 CW * ‖Y‖ ^ 2) :
        |x * y * z| ≤ CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |x| * |y| * |z| ≤ (CA * ‖Y‖) * (max 0 CW * ‖Y‖ ^ 2) * (max 0 CW * ‖Y‖ ^ 2) :=
            mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (by positivity)) hz
              (abs_nonneg _) (by positivity)
        _ = CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 5 := by ring
        _ ≤ CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := mul_le_mul_of_nonneg_left hY5 (by positivity)
    have hc : |b1 * b2 * b3| ≤ (max 0 CW) ^ 3 * ‖Y‖ ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |b1| * |b2| * |b3| ≤
            (max 0 CW * ‖Y‖ ^ 2) * (max 0 CW * ‖Y‖ ^ 2) * (max 0 CW * ‖Y‖ ^ 2) :=
            mul_le_mul (mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)) hb3
              (abs_nonneg _) (by positivity)
        _ = (max 0 CW) ^ 3 * ‖Y‖ ^ 6 := by ring
        _ ≤ (max 0 CW) ^ 3 * ‖Y‖ ^ 4 := mul_le_mul_of_nonneg_left hY6 (by positivity)
    have hq1 := hq a1 a2 b3 ha1 ha2 hb3
    have hq2 : |a1 * b2 * a3| ≤ CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 := by
      rw [show a1 * b2 * a3 = a1 * a3 * b2 by ring]; exact hq a1 a3 b2 ha1 ha3 hb2
    have hq3 : |b1 * a2 * a3| ≤ CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 := by
      rw [show b1 * a2 * a3 = a2 * a3 * b1 by ring]; exact hq a2 a3 b1 ha2 ha3 hb1
    have hl1 := hl a1 b2 b3 ha1 hb2 hb3
    have hl2 : |b1 * a2 * b3| ≤ CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := by
      rw [show b1 * a2 * b3 = a2 * b1 * b3 by ring]; exact hl a2 b1 b3 ha2 hb1 hb3
    have hl3 : |b1 * b2 * a3| ≤ CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 := by
      rw [show b1 * b2 * a3 = a3 * b1 * b2 by ring]; exact hl a3 b1 b2 ha3 hb1 hb2
    calc |a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3 +
          a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3 + b1 * b2 * b3|
        ≤ |a1 * a2 * b3| + |a1 * b2 * a3| + |b1 * a2 * a3| +
          |a1 * b2 * b3| + |b1 * a2 * b3| + |b1 * b2 * a3| + |b1 * b2 * b3| := by
          linarith [abs_add_le (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3 +
              a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3) (b1 * b2 * b3),
            abs_add_le (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3 +
              a1 * b2 * b3 + b1 * a2 * b3) (b1 * b2 * a3),
            abs_add_le (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3 + a1 * b2 * b3) (b1 * a2 * b3),
            abs_add_le (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3) (a1 * b2 * b3),
            abs_add_le (a1 * a2 * b3 + a1 * b2 * a3) (b1 * a2 * a3),
            abs_add_le (a1 * a2 * b3) (a1 * b2 * a3)]
      _ ≤ CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 + CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 +
            CA ^ 2 * max 0 CW * ‖Y‖ ^ 4 + CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 +
            CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 + CA * (max 0 CW) ^ 2 * ‖Y‖ ^ 4 +
            (max 0 CW) ^ 3 * ‖Y‖ ^ 4 := by gcongr
      _ = K * ‖Y‖ ^ 4 := by dsimp [K]; ring
  rw [linMonomialMat_mulVec_monomialVec 3 A Y, pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) 4)]
  fin_cases r
  · convert htriple (u 0) (u 0) (u 0) (w 0) (w 0) (w 0) hu0 hu0 hu0 hw0 hw0 hw0 using 1
    congr 1; simp [monomialVec_apply]; ring
  · convert htriple (u 0) (u 0) (u 1) (w 0) (w 0) (w 1) hu0 hu0 hu1 hw0 hw0 hw1 using 1
    congr 1; simp [monomialVec_apply]; ring
  · convert htriple (u 0) (u 1) (u 1) (w 0) (w 1) (w 1) hu0 hu1 hu1 hw0 hw1 hw1 using 1
    congr 1; simp [monomialVec_apply]; ring
  · convert htriple (u 1) (u 1) (u 1) (w 1) (w 1) (w 1) hu1 hu1 hu1 hw1 hw1 hw1 using 1
    congr 1; simp [monomialVec_apply]; ring

end Papers.arxiv_2504_00268
