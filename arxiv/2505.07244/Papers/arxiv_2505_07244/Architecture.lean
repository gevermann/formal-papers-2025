module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SmallDelayAttraction
public import Papers.arxiv_2505_07244.LevelSetSeparation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural DDE Architectures and Small-Delay Dynamics

Formalization of Section 2.2 (`\label{sec:architecture}`: *Neural DDE Architectures*), the
parameterized architecture and matrix $\ell^\infty$ operator norm of Section 3.1, and Section 4
(`\label{sec:dde_small_delay}`: *Delay Differential Equations with Small Delay*, Sections 4.1--4.5)
of Christian Kuehn and Sara-Viola Kuntz, *The Influence of the Memory Capacity of Neural DDEs on
the Universal Approximation Property*, `arXiv:2505.07244v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07244.matrixSupNorm`, `Papers.arxiv_2505_07244.rectId`,
  `Papers.arxiv_2505_07244.DDEWeights`, `Papers.arxiv_2505_07244.FullRankWeights`:
  matrix $\ell^\infty$ operator norm, rectangular identity matrices
  $\mathrm{Id}_{r,s}$, and weight-and-bias parameter spaces $\mathbb{V}, \mathbb{V}^\ast$.
- `Papers.arxiv_2505_07244.NDDEData`, `Papers.arxiv_2505_07244.NDDEData.AssVectorField`,
  `Papers.arxiv_2505_07244.lem_dde_regularity`, `Papers.arxiv_2505_07244.lem_ndde_regularity`,
  `Papers.arxiv_2505_07244.NDDEClass`, `Papers.arxiv_2505_07244.NDDENonAug`,
  `Papers.arxiv_2505_07244.NDDEAug`, `Papers.arxiv_2505_07244.paramField`,
  `Papers.arxiv_2505_07244.NDDEParamClass`, `Papers.arxiv_2505_07244.ThetaSpace`:
  general and parameterized neural DDE architectures, well-definedness, $C^k$ smooth dependence,
  and non-augmented vs. augmented classes.
- `Papers.arxiv_2505_07244.thm_dde_existence_uniqueness`,
  `Papers.arxiv_2505_07244.AssWeaklyNonlinear`, `Papers.arxiv_2505_07244.thm_global_existence`,
  `Papers.arxiv_2505_07244.IsSpecialSolution`,
  `Papers.arxiv_2505_07244.thm_special_solutions_uniqueness`,
  `Papers.arxiv_2505_07244.thm_special_solutions_exp_attraction`,
  `Papers.arxiv_2505_07244.cor_inertial_manifold`,
  `Papers.arxiv_2505_07244.lem_special_solutions`,
  `Papers.arxiv_2505_07244.thm_special_solutions_ode`,
  `Papers.arxiv_2505_07244.NDDEWeaklyNonlinearClass`,
  `Papers.arxiv_2505_07244.thm_ndde_extended`:
  small-delay DDE theory and global weakly nonlinear neural DDE extension (Sections 4.1--4.5).
- `Papers.arxiv_2505_07244.linearStepPoly`, `Papers.arxiv_2505_07244.ex_linear1_nonunique`,
  `Papers.arxiv_2505_07244.ex_linear1_lambertW`,
  `Papers.arxiv_2505_07244.ex_linear1_method_of_steps`,
  `Papers.arxiv_2505_07244.ex_linear2_inertial_and_tube`,
  `Papers.arxiv_2505_07244.ex_linear3_generating_ode`:
  the running scalar pure-delay linear DDE examples.

## Source correspondence

- `\label{ass:vectorfield}`, `\label{def:DDEweightspace}`: Section 2.2.
- `\label{def:NDDEparameterized}`, `\label{eq:matrixnorm}`: Section 3.1.
- `\label{th:DDEexistenceuniqueness}`,
  `\label{th:globalexistence}`: Section 4.1.
- `\label{def:specialsolution}`,
  `\label{ex:linear1}`: Section 4.2.
- `\label{th:specialsolutions_expattraction}`,
  `\label{ex:linear2}`: Section 4.3.
- `\label{lem:specialsolutions}`,
  `\label{ex:linear3}`: Section 4.4.
- `\label{def:NDDEglobal}`, `\label{th:NDDEextended}`: Section 4.5.

## Formalization Notes

- `\label{lem:ndde_regularity}` (`paper.tex:655`): writes $\Phi \in C^k(\mathcal{X}, \mathbb{R})$
  instead of $\Phi \in C^k(\mathcal{X}, \mathbb{R}^q)$ (fixed in `\label{def:NDDE}` at
  `paper.tex:674`); proved for general output dimension $q$ in `lem_ndde_regularity`.
- `\label{ex:linear1}` (`paper.tex:1304-1306`): the method-of-steps polynomial displays upper sum
  index $m$ while writing $t \in [(n-1)\tau, n\tau]$ and omits the initial-time shift $-t_0$;
  proved for arbitrary $t_0 \in \mathbb{R}$ on $[t_0 + (N-1)\tau, t_0 + N\tau]$ in
  `ex_linear1_method_of_steps` (and specialized to $t_0 = 0$ in `ex_linear1_method_of_steps_zero`).
-/

public section

namespace Papers.arxiv_2505_07244

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

local notation "H[" τ ", " m "]" => C(Icc (-τ) 0, Fin m → ℝ)

/-! ### 1. Matrix $\ell^\infty$ Norm, Rectangular Identities, and Weight Spaces -/

section MatrixAndWeights

/-- Matrix $\ell^\infty$ operator norm $\|A\|_\infty = \max_i \sum_j |A_{i,j}|$. -/
noncomputable def matrixSupNorm {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin r ↦ ∑ j : Fin s, ‖A i j‖₊)

theorem matrixSupNorm_nonneg {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) : 0 ≤ matrixSupNorm A :=
  NNReal.coe_nonneg _

theorem row_sum_le_matrixSupNorm {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) (i : Fin r) :
    ∑ j : Fin s, |A i j| ≤ matrixSupNorm A := by
  have hle : (∑ j : Fin s, ‖A i j‖₊) ≤ Finset.univ.sup fun i' : Fin r ↦ ∑ j : Fin s, ‖A i' j‖₊ :=
    Finset.le_sup (f := fun i' : Fin r ↦ ∑ j : Fin s, ‖A i' j‖₊) (Finset.mem_univ i)
  have hcoe : (↑(∑ j : Fin s, ‖A i j‖₊) : ℝ) = ∑ j : Fin s, |A i j| := by simp
  rw [← hcoe, matrixSupNorm]
  exact NNReal.coe_le_coe.mpr hle

theorem matrixSupNorm_le_iff {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    matrixSupNorm A ≤ C ↔ ∀ i : Fin r, ∑ j : Fin s, |A i j| ≤ C := by
  lift C to ℝ≥0 using hC
  have hcoe (i : Fin r) : (↑(∑ j : Fin s, ‖A i j‖₊) : ℝ) = ∑ j : Fin s, |A i j| := by simp
  rw [matrixSupNorm, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [← hcoe i]; exact NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
  · refine NNReal.coe_le_coe.mp ?_; rw [hcoe i]; exact h i

theorem norm_mulVec_le_matrixSupNorm {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) (x : Fin s → ℝ) :
    ‖A.mulVec x‖ ≤ matrixSupNorm A * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matrixSupNorm_nonneg A) (norm_nonneg x))).mpr
    fun i ↦ ?_
  calc |(A.mulVec x) i| = |∑ j : Fin s, A i j * x j| := rfl
    _ ≤ ∑ j : Fin s, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin s, |A i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j : Fin s, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixSupNorm A * ‖x‖ := mul_le_mul_of_nonneg_right (row_sum_le_matrixSupNorm A i)
          (norm_nonneg x)

/-- Variational characterization $\|A\|_\infty = \sup_{\|x\|_\infty = 1} \|A x\|_\infty$ for $s
> 0$. -/
theorem matrixSupNorm_eq_sSup_unitSphere {r s : ℕ} (hs : 0 < s) (A : Matrix (Fin r) (Fin s) ℝ) :
    matrixSupNorm A = sSup ((fun x : Fin s → ℝ ↦ ‖A.mulVec x‖) '' {x | ‖x‖ = 1}) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let S := (fun x : Fin s → ℝ ↦ ‖A.mulVec x‖) '' {x | ‖x‖ = 1}
  have h1_norm : ‖(fun _ : Fin s ↦ (1 : ℝ))‖ = 1 := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    · simp
  have hne : S.Nonempty := ⟨_, ⟨fun _ ↦ 1, h1_norm, rfl⟩⟩
  have hbdd : BddAbove S := ⟨matrixSupNorm A, by
    rintro _ ⟨x, hx, rfl⟩
    have hm := norm_mulVec_le_matrixSupNorm A x
    rwa [hx, mul_one] at hm⟩
  apply le_antisymm
  · refine (matrixSupNorm_le_iff A
        (Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)).mpr
      fun i ↦ ?_
    let x : Fin s → ℝ := fun j ↦ if 0 ≤ A i j then 1 else -1
    have hx_abs : ∀ j, |x j| = 1 := fun j ↦ by dsimp [x]; split_ifs <;> norm_num
    have hx_norm : ‖x‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ (hx_abs j).le)
      (by simpa [hx_abs ⟨0, hs⟩] using norm_le_pi_norm x ⟨0, hs⟩)
    have hrow : (A.mulVec x) i = ∑ j : Fin s, |A i j| := by
      change ∑ j : Fin s, A i j * x j = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]; split_ifs with h <;>
        [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (not_le.mp h)]]
    calc ∑ j : Fin s, |A i j| ≤ |(A.mulVec x) i| := by rw [hrow]; exact le_abs_self _
      _ ≤ ‖A.mulVec x‖ := norm_le_pi_norm (A.mulVec x) i
      _ ≤ sSup S := le_csSup hbdd ⟨x, hx_norm, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hm := norm_mulVec_le_matrixSupNorm A x
    rwa [hx, mul_one] at hm

/-- Rectangular identity matrix $\mathrm{Id}_{r, s} \in \mathbb{R}^{r \times s}$ with ones on the
main diagonal and zeros elsewhere (`paper.tex:915`). -/
@[expose] def rectId (r s : ℕ) : Matrix (Fin r) (Fin s) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem rectId_apply (r s : ℕ) (i : Fin r) (j : Fin s) :
    rectId r s i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

theorem matrixSupNorm_smul_rectId {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) :
    matrixSupNorm (w • rectId r s) = w := by
  apply le_antisymm
  · refine (matrixSupNorm_le_iff _ hw).mpr fun i ↦ ?_
    by_cases his : (i : ℕ) < s
    · let j₀ : Fin s := ⟨i, his⟩
      have hsum : (∑ j : Fin s, |(w • rectId r s) i j|) = |w| := by
        rw [Finset.sum_eq_single j₀]
        · simp [rectId, j₀]
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [rectId, hne]
        · intro h; exact False.elim (h (Finset.mem_univ j₀))
      rw [hsum, abs_of_nonneg hw]
    · have h0 : (∑ j : Fin s, |(w • rectId r s) i j|) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : (i : ℕ) ≠ (j : ℕ) := by omega
          simp [rectId, hne]
      rw [h0]; exact hw
  · let i₀ : Fin r := ⟨0, hr⟩
    let j₀ : Fin s := ⟨0, hs⟩
    have hrow := row_sum_le_matrixSupNorm (w • rectId r s) i₀
    have hle : |(w • rectId r s) i₀ j₀| ≤ ∑ j : Fin s, |(w • rectId r s) i₀ j| :=
      Finset.single_le_sum (f := fun j : Fin s ↦ |(w • rectId r s) i₀ j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    have hval : |(w • rectId r s) i₀ j₀| = w := by simp [rectId, i₀, j₀, abs_of_nonneg hw]
    linarith

theorem smul_rectId_mulVec_left_inv {n m : ℕ} (hnm : n ≤ m) {w : ℝ} (hw : w ≠ 0)
    (x : Fin n → ℝ) :
    ((1 / w) • rectId n m).mulVec ((w • rectId m n).mulVec x) = x := by
  ext i
  let i' : Fin m := ⟨i, lt_of_lt_of_le i.2 hnm⟩
  have h1 : ((w • rectId m n).mulVec x) i' = w * x i := by
    change ∑ j : Fin n, (w * if (i' : ℕ) = (j : ℕ) then 1 else 0) * x j = w * x i
    rw [Finset.sum_eq_single i]
    · simp [i']
    · intro j _ hj
      have hne : (i' : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  change ∑ k : Fin m, ((1 / w) * if (i : ℕ) = (k : ℕ) then 1 else 0) *
    ((w • rectId m n).mulVec x) k = x i
  rw [Finset.sum_eq_single i']
  · simp [i', h1, hw]
  · intro k _ hk
    have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ i'))

/-- Parameter space $\mathbb{V} = \mathbb{R}^{m \times n} \times \mathbb{R}^{q \times m} \times
\mathbb{R}^m \times \mathbb{R}^q$ of affine weights and biases. -/
abbrev DDEWeights (n m q : ℕ) : Type :=
  Matrix (Fin m) (Fin n) ℝ × Matrix (Fin q) (Fin m) ℝ × (Fin m → ℝ) × (Fin q → ℝ)

/-- Subset $\mathbb{V}^\ast \subset \mathbb{V}$ where both $W$ and $\widetilde{W}$ have full
rank. -/
@[expose] def FullRankWeights (n m q : ℕ) : Set (DDEWeights n m q) :=
  {V | V.1.rank = min m n ∧ V.2.1.rank = min q m}

/-- Complement $\mathbb{V}^0 = \mathbb{V} \setminus \mathbb{V}^\ast$ where at least one weight
matrix does not have full rank. -/
@[expose] def NonFullRankWeights (n m q : ℕ) : Set (DDEWeights n m q) :=
  (FullRankWeights n m q)ᶜ

end MatrixAndWeights

/-! ### 2. Neural DDE Architectures and Regularity (Section 2.2 & Section 3.1) -/

section Architecture

/-- Concrete data specifying a neural DDE architecture: open sets $\Omega_t \subset \mathbb{R}$ and
$\Omega_y \subset C([-\tau, 0], \mathbb{R}^m)$, vector field $F$, affine weights
$(W, \widetilde{W}, b, \tilde{b}) \in \mathbb{V}$, and trajectory family
$y_0 \mapsto y(0, c_{y_0})$. -/
structure NDDEData (n m q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) where
  /-- Open time domain $\Omega_t \subset \mathbb{R}$ of the delay vector field. -/
  Ω_t : Set ℝ
  /-- Open history-space domain $\Omega_y \subset C([-\tau, 0], \mathbb{R}^m)$. -/
  Ω_y : Set H[τ, m]
  /-- Nonautonomous retarded vector field $F : \mathbb{R} \times C([-\tau, 0], \mathbb{R}^m) \to
  \mathbb{R}^m$. -/
  F : ℝ × H[τ, m] → (Fin m → ℝ)
  /-- Input affine-layer weight matrix $W \in \mathbb{R}^{m \times n}$. -/
  W : Matrix (Fin m) (Fin n) ℝ
  /-- Output affine-layer weight matrix $\widetilde{W} \in \mathbb{R}^{q \times m}$. -/
  Wtilde : Matrix (Fin q) (Fin m) ℝ
  /-- Input affine-layer bias vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Output affine-layer bias vector $\tilde{b} \in \mathbb{R}^q$. -/
  btilde : Fin q → ℝ
  /-- Trajectory family $y_0 \mapsto y(0, c_{y_0})$ solving the neural DDE from constant initial
  history $c_{y_0}$. -/
  sol : (Fin m → ℝ) → ℝ → (Fin m → ℝ)

namespace NDDEData

variable {n m q : ℕ} {τ T : ℝ} {X : Set (Fin n → ℝ)} (D : NDDEData n m q τ T X)

/-- First affine layer $\lambda(x) = W x + b$. -/
@[expose] def inputLayer (x : Fin n → ℝ) : Fin m → ℝ := affineMap D.W D.b x

theorem inputLayer_apply (x : Fin n → ℝ) : D.inputLayer x = affineMap D.W D.b x := rfl

/-- Second affine layer $\tilde{\lambda}(y) = \widetilde{W} y + \tilde{b}$. -/
@[expose] def outputLayer (y : Fin m → ℝ) : Fin q → ℝ := affineMap D.Wtilde D.btilde y

theorem outputLayer_apply (y : Fin m → ℝ) : D.outputLayer y = affineMap D.Wtilde D.btilde y := rfl

/-- Set of activated states $\mathcal{A} = \lambda(\mathcal{X})$. -/
@[expose] def activatedSet : Set (Fin m → ℝ) := D.inputLayer '' X

/-- Set of constant initial histories $\Omega_0 = \{c_{y_0} : y_0 \in \mathcal{A}\}$. -/
@[expose] def initSet : Set H[τ, m] := ODE.constHistory τ '' D.activatedSet

/-- Input-output map $\Phi(x) = \tilde{\lambda}(y(0, c_{\lambda(x)})(T))$. -/
@[expose] def eval (x : Fin n → ℝ) : Fin q → ℝ := D.outputLayer (D.sol (D.inputLayer x) T)

theorem eval_apply (x : Fin n → ℝ) : D.eval x = D.outputLayer (D.sol (D.inputLayer x) T) := rfl

/-- Weights tuple $(W, \widetilde{W}, b, \tilde{b}) \in \mathbb{V}$. -/
@[expose] def weights : DDEWeights n m q := (D.W, D.Wtilde, D.b, D.btilde)

/-- **Assumption 2.2** (*Neural DDE Well-Definedness*):
$\Omega = \Omega_t \times \Omega_y$ is open, $[0, T] \subset \Omega_t$, $\Omega_0 \subset \Omega_y$,
and for each $y_0 \in \mathcal{A}$ the trajectory `D.sol y₀` solves $y'(t) = F(t, y_t)$ on $[0, T]$
with initial history $c_{y_0}$ and history slices remaining in $\Omega_y$. -/
@[expose] def AssVectorField : Prop :=
  IsOpen D.Ω_t ∧ IsOpen D.Ω_y ∧ Icc 0 T ⊆ D.Ω_t ∧ D.initSet ⊆ D.Ω_y ∧
    ∀ y₀ ∈ D.activatedSet,
      ODE.IsNonautRetardedSolOn τ D.F 0 T (ODE.constHistory τ y₀) (D.sol y₀) ∧
        ∀ t ∈ Icc 0 T, ODE.historySlice τ (D.sol y₀) t ∈ D.Ω_y

/-- Uniqueness of solutions of $y'(t) = F(t, y_t)$ in $\Omega_t \times \Omega_y$ on $[-\tau, T]$
for all $y_0 \in \mathcal{A}$. -/
@[expose] def HasUniqueSol : Prop :=
  ∀ y₀ ∈ D.activatedSet, ∀ z : ℝ → (Fin m → ℝ),
    ODE.IsNonautRetardedSolOn τ D.F 0 T (ODE.constHistory τ y₀) z →
      (∀ t ∈ Icc 0 T, ODE.historySlice τ z t ∈ D.Ω_y) →
      EqOn z (D.sol y₀) (Icc (-τ) T)

/-- Global $K$-Lipschitz condition in the second variable on $\Omega_t \times S$. -/
@[expose] def IsLipschitzSndOn (S : Set H[τ, m]) (K : ℝ) : Prop :=
  ∀ t ∈ D.Ω_t, ∀ u ∈ S, ∀ v ∈ S, ‖D.F (t, u) - D.F (t, v)‖ ≤ K * ‖u - v‖

/-- Validity predicate for `NDDEData` at regularity $k \in \mathbb{N} \cup \{\infty\}$. -/
@[expose] def IsValid (k : ℕ∞) : Prop :=
  0 ≤ τ ∧ τ ≤ T ∧ D.AssVectorField ∧ D.HasUniqueSol ∧ ContinuousOn D.eval X ∧
    ((1 : ℕ∞) ≤ k → ODE.IsContDiffBoundedSnd k (D.Ω_t ×ˢ D.Ω_y) D.F)

end NDDEData

private lemma contDiff_affine {r s : ℕ} (k : ℕ∞ω) (W : Matrix (Fin r) (Fin s) ℝ) (b : Fin r → ℝ) :
    ContDiff ℝ k (affineMap W b) := by
  have hfun : affineMap W b = fun x i ↦ (∑ j : Fin s, W i j * x j) + b i := by
    ext x i; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦
    (ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦
      (contDiff_const (c := W i j)).mul (contDiff_apply ℝ (fun _ : Fin s ↦ ℝ) j)).add contDiff_const

/-- **Lemma 2.3** (*DDE Local Existence, Uniqueness, Differentiability*): for $F \in
C^{0,k}_b(\Omega, \mathbb{R}^m)$ on open
$\Omega \subset \mathbb{R} \times \mathcal{C}$ with $k \ge 1$ and $(t_0, u_0) \in \Omega$, there
exist $c > 0$, an open neighborhood $U$ of $u_0$, and unique local solutions $y(t_0, u)$ on
$[t_0 - \tau, t_0 + c]$ in $\Omega$ depending $C^k$-smoothly on $u \in U$. -/
theorem lem_dde_regularity {m : ℕ} {τ t₀ : ℝ} {k : ℕ∞} {Ω : Set (ℝ × H[τ, m])}
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} {u₀ : H[τ, m]}
    (hτ : 0 ≤ τ) (hΩ : IsOpen Ω) (hk : (1 : ℕ∞) ≤ k)
    (hF : ODE.IsContDiffBoundedSnd k Ω F) (hu₀ : (t₀, u₀) ∈ Ω) :
    ∃ U : Set H[τ, m], ∃ c > 0, ∃ sol : H[τ, m] → ℝ → (Fin m → ℝ),
      IsOpen U ∧ u₀ ∈ U ∧
      (∀ u ∈ U, Continuous (sol u) ∧ ODE.IsNonautRetardedSolOn τ F t₀ (t₀ + c) u (sol u) ∧
        (∀ t ∈ Icc t₀ (t₀ + c), (t, ODE.historySlice τ (sol u) t) ∈ Ω) ∧
        ∀ z : ℝ → (Fin m → ℝ), ODE.IsNonautRetardedSolOn τ F t₀ (t₀ + c) u z →
          (∀ t ∈ Icc t₀ (t₀ + c), (t, ODE.historySlice τ z t) ∈ Ω) →
          EqOn z (sol u) (Icc (t₀ - τ) (t₀ + c))) ∧
      ∀ t ∈ Icc (t₀ - τ) (t₀ + c), ContDiffOn ℝ k (fun u ↦ sol u t) U := by
  obtain ⟨U, c, hc, sol, _, hU, hu₀U, hsol, _, _, hpt, _⟩ :=
    ODE.exists_local_contDiffOn_of_isContDiffBoundedSnd hτ hΩ hk hF hu₀
  exact ⟨U, c, hc, sol, hU, hu₀U, hsol, hpt⟩

/-- **Lemma 2.4** (*Neural DDE Regularity*):
if `D` satisfies Assumption 2.2 (`AssVectorField`) on an open set $\mathcal{X} \subset \mathbb{R}^n$
with $0 \le \tau, 0 \le T$ and $F \in C^{0,k}_b(\Omega_t \times \Omega_y, \mathbb{R}^m)$
($k \ge 1$), then solutions on $[-\tau, T]$ in $\Omega_y$ are unique and
$\Phi \in C^k(\mathcal{X}, \mathbb{R}^q)$. -/
theorem lem_ndde_regularity {n m q : ℕ} {τ T : ℝ} {k : ℕ∞} {X : Set (Fin n → ℝ)}
    (D : NDDEData n m q τ T X) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hX : IsOpen X) (hk : (1 : ℕ∞) ≤ k)
    (hass : D.AssVectorField) (hF : ODE.IsContDiffBoundedSnd k (D.Ω_t ×ˢ D.Ω_y) D.F) :
    D.HasUniqueSol ∧ ContDiffOn ℝ k D.eval X := by
  rcases hass with ⟨hΩt, hΩy, hIcc_t, hinit_y, hsol_D⟩
  have hΩ : IsOpen (D.Ω_t ×ˢ D.Ω_y) := hΩt.prod hΩy
  have huniq : D.HasUniqueSol := by
    intro y₀ hy₀ z hz hz_y
    obtain ⟨hy_sol, hy_y⟩ := hsol_D y₀ hy₀
    have hyΩ : ∀ t ∈ Icc 0 T, (t, ODE.historySlice τ (D.sol y₀) t) ∈ D.Ω_t ×ˢ D.Ω_y :=
      fun t ht ↦ ⟨hIcc_t ht, hy_y t ht⟩
    have hzΩ : ∀ t ∈ Icc 0 T, (t, ODE.historySlice τ z t) ∈ D.Ω_t ×ˢ D.Ω_y :=
      fun t ht ↦ ⟨hIcc_t ht, hz_y t ht⟩
    obtain ⟨U, sol', _, _, hu₀U, hprop, _, _, _, _⟩ :=
      ODE.exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ hT hΩ hk hF hy_sol hyΩ
    have h1 := (hprop _ hu₀U).2.2.2 z hz hzΩ
    have h2 := (hprop _ hu₀U).2.2.2 (D.sol y₀) hy_sol hyΩ
    intro r hr
    have hr' : r ∈ Icc (0 - τ) T := by simpa using hr
    exact (h1 hr').trans (h2 hr').symm
  refine ⟨huniq, fun x₀ hx₀ ↦ ?_⟩
  let y₀ := D.inputLayer x₀
  have hy₀ : y₀ ∈ D.activatedSet := ⟨x₀, hx₀, rfl⟩
  obtain ⟨hy_sol, hy_y⟩ := hsol_D y₀ hy₀
  have hyΩ : ∀ t ∈ Icc 0 T, (t, ODE.historySlice τ (D.sol y₀) t) ∈ D.Ω_t ×ˢ D.Ω_y :=
    fun t ht ↦ ⟨hIcc_t ht, hy_y t ht⟩
  obtain ⟨U, sol', _, hU, hu₀U, hprop, _, _, hpt, _⟩ :=
    ODE.exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ hT hΩ hk hF hy_sol hyΩ
  have hT_mem : T ∈ Icc (0 - τ) T := ⟨by linarith, le_rfl⟩
  have hsol'_T : ContDiffAt ℝ k (fun u ↦ sol' u T) (ODE.constHistory τ y₀) :=
    (hpt T hT_mem).contDiffAt (hU.mem_nhds hu₀U)
  let initMap : (Fin n → ℝ) → H[τ, m] := fun x ↦ ODE.constHistory τ (D.inputLayer x)
  have hinit_smooth : ContDiff ℝ k initMap :=
    (ODE.contDiff_constHistory τ).comp (contDiff_affine k D.W D.b)
  have hout_smooth : ContDiff ℝ k D.outputLayer := contDiff_affine k D.Wtilde D.btilde
  have hcomp_in : ContDiffAt ℝ k (fun x ↦ sol' (initMap x) T) x₀ :=
    ContDiffAt.comp (g := fun u ↦ sol' u T) x₀ hsol'_T hinit_smooth.contDiffAt
  have hcomp_at : ContDiffAt ℝ k (fun x ↦ D.outputLayer (sol' (initMap x) T)) x₀ :=
    ContDiffAt.comp (g := D.outputLayer) x₀ hout_smooth.contDiffAt hcomp_in
  have hev : (fun x ↦ D.outputLayer (sol' (initMap x) T)) =ᶠ[𝓝 x₀] D.eval := by
    have hnhds : X ∩ initMap ⁻¹' U ∈ 𝓝 x₀ :=
      (hX.inter (hU.preimage hinit_smooth.continuous)).mem_nhds ⟨hx₀, hu₀U⟩
    filter_upwards [hnhds] with x ⟨hxX, hxU⟩
    obtain ⟨hx_sol, hx_y⟩ := hsol_D (D.inputLayer x) ⟨x, hxX, rfl⟩
    have heq := (hprop (initMap x) hxU).2.2.2 (D.sol (D.inputLayer x)) hx_sol
      (fun t ht ↦ ⟨hIcc_t ht, hx_y t ht⟩) hT_mem
    simp [NDDEData.eval, heq]
  exact (hcomp_at.congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- General neural DDE class $\textup{NDDE}^k_\tau(\mathcal{X}, \mathbb{R}^q)$ at fixed hidden
dimension $m$. -/
@[expose] def InNDDEDim (k : ℕ∞) (n m q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → (Fin q → ℝ)) : Prop :=
  ∃ D : NDDEData n m q τ T X, D.IsValid k ∧ EqOn Φ D.eval X

/-- General neural DDE class $\textup{NDDE}^k_\tau(\mathcal{X}, \mathbb{R}^q)$ (`\label{def:NDDE}`,
with $m \in \mathbb{N} = \{1, 2, \dots\}$ per `paper.tex:2345`). -/
@[expose] def NDDEClass (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, 0 < m ∧ InNDDEDim k n m q τ T X Φ}

/-- Non-augmented neural DDE class $\textup{NDDE}^k_{\tau,\textup{N}}(\mathcal{X}, \mathbb{R}^q)$
($1 \le m \le \max\{n, q\}$). -/
@[expose] def NDDENonAug (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, 0 < m ∧ m ≤ max n q ∧ InNDDEDim k n m q τ T X Φ}

/-- Augmented neural DDE class $\textup{NDDE}^k_{\tau,\textup{A}}(\mathcal{X}, \mathbb{R}^q)$
($m > \max\{n, q\}$). -/
@[expose] def NDDEAug (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, max n q < m ∧ InNDDEDim k n m q τ T X Φ}

/-- Partition identity $\textup{NDDE}^k_\tau = \textup{NDDE}^k_{\tau,\textup{N}} \cup
\textup{NDDE}^k_{\tau,\textup{A}}$. -/
theorem nddeClass_eq_union (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    NDDEClass k n q τ T X = NDDENonAug k n q τ T X ∪ NDDEAug k n q τ T X := by
  ext Φ; refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hD⟩
    by_cases hle : m ≤ max n q
    · exact Or.inl ⟨m, hm, hle, hD⟩
    · exact Or.inr ⟨m, not_le.mp hle, hD⟩
  · rintro (⟨m, hm, _, hD⟩ | ⟨m, hgt, hD⟩)
    · exact ⟨m, hm, hD⟩
    · exact ⟨m, lt_of_le_of_lt (Nat.zero_le _) hgt, hD⟩

/-- Parameterized neural DDE data for a fixed parameterized vector
field $f_{\textup{DDE}} : \mathcal{C} \times \mathbb{R}^p \to \mathbb{R}^m$ and parameter function
$\theta : \mathbb{R} \to \mathbb{R}^p$. -/
@[expose] def paramField {m p : ℕ} {τ : ℝ} (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ))
    (θ : ℝ → (Fin p → ℝ)) : ℝ × H[τ, m] → (Fin m → ℝ) :=
  fun q ↦ fDDE (q.2, θ q.1)

/-- Space $\Theta^k(\mathbb{R}, \mathbb{R}^p)$ of admissible parameter functions for fixed
$(f_{\textup{DDE}}, W, \widetilde{W}, b, \tilde{b})$. -/
@[expose] def ThetaSpace (k : ℕ∞) {n m q p : ℕ} (τ T : ℝ) (X : Set (Fin n → ℝ))
    (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ))
    (W : Matrix (Fin m) (Fin n) ℝ) (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (b : Fin m → ℝ) (btilde : Fin q → ℝ) : Set (ℝ → (Fin p → ℝ)) :=
  {θ | ∃ D : NDDEData n m q τ T X, D.F = paramField fDDE θ ∧ D.W = W ∧ D.Wtilde = Wtilde ∧
    D.b = b ∧ D.btilde = btilde ∧ D.IsValid k}

/-- Parameterized neural DDE class $\textup{NDDE}^k_{\tau, \theta}(\mathcal{X}, \mathbb{R}^q)$ for a
fixed parameterized vector field $f_{\textup{DDE}}$. -/
@[expose] def NDDEParamClass (k : ℕ∞) {n m q p : ℕ} (τ T : ℝ) (X : Set (Fin n → ℝ))
    (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ θ : ℝ → (Fin p → ℝ), ∃ D : NDDEData n m q τ T X,
    D.F = paramField fDDE θ ∧ D.IsValid k ∧ EqOn Φ D.eval X}

theorem nddeParamClass_subset_nddeClass (k : ℕ∞) {n m q p : ℕ} (hm : 0 < m) (τ T : ℝ)
    (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ)) :
    NDDEParamClass k τ T X fDDE ⊆ NDDEClass k n q τ T X := by
  rintro Φ ⟨_, D, _, hval, heq⟩
  exact ⟨m, hm, D, hval, heq⟩

end Architecture

/-! ### 3. DDEs with Small Delay and Weakly Nonlinear Neural DDEs (Section 4.1--4.5) -/

section SmallDelayTheory

/-- **Theorem 4.1** (*DDE Local Existence, Uniqueness, Continuous Dependence*). -/
theorem thm_dde_existence_uniqueness {m : ℕ} {τ t₀ : ℝ} {Ω : Set (ℝ × H[τ, m])}
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} {u₀ : H[τ, m]}
    (hτ : 0 ≤ τ) (hΩ : IsOpen Ω) (hFc : ContinuousOn F Ω)
    (hcomp : ODE.IsCompactLipschitzSnd Ω F) (hu₀ : (t₀, u₀) ∈ Ω) :
    ∃ η > 0, ∃ c > 0, ∃ L > 0, ∃ sol : H[τ, m] → ℝ → (Fin m → ℝ),
      (∀ u ∈ ball u₀ η, Continuous (sol u) ∧
        ODE.IsNonautRetardedSolOn τ F t₀ (t₀ + c) u (sol u) ∧
        (∀ t ∈ Icc t₀ (t₀ + c), (t, ODE.historySlice τ (sol u) t) ∈ Ω) ∧
        ∀ z : ℝ → (Fin m → ℝ), ODE.IsLocalNonautRetardedSol τ F Ω t₀ c u z →
          EqOn z (sol u) (Ico (t₀ - τ) (t₀ + c))) ∧
      ∀ u ∈ ball u₀ η, ∀ v ∈ ball u₀ η, ∀ t ∈ Icc t₀ (t₀ + c),
        ‖sol u t - sol v t‖ ≤ ‖u - v‖ * Real.exp (L * (t - t₀)) := by
  obtain ⟨η, hη, c, hc, L, hL, sol, hsol, hlip⟩ :=
    ODE.exists_local_sol_of_isCompactLipschitzSnd hτ hΩ hFc hcomp hu₀
  refine ⟨η, hη, c, hc, L, hL, sol, fun u hu ↦ ?_, fun u hu v hv t ht ↦ ?_⟩
  · obtain ⟨hc_u, hsol_u, hΩ_u, _⟩ := hsol u hu
    refine ⟨hc_u, hsol_u, hΩ_u, fun z hz ↦ ?_⟩
    have hloc_u : ODE.IsLocalNonautRetardedSol τ F Ω t₀ c u (sol u) :=
      hsol_u.isLocalNonautRetardedSol hc (fun r hr ↦ hΩ_u r ⟨hr.1, hr.2.le⟩)
    simpa using ODE.eqOn_of_isLocalNonautRetardedSol hFc hcomp hz hloc_u
  · have hcu := (hsol u hu).1; have hcv := (hsol v hv).1
    have hle := ODE.norm_le_norm_historySlice (t := t) hτ (hcu.sub hcv).continuousOn
    rw [ODE.historySlice_sub_of_continuousOn hcu.continuousOn hcv.continuousOn] at hle
    exact (by simpa using hle : ‖sol u t - sol v t‖ ≤ _).trans (hlip u hu v hv t ht)

/-- **Assumption 4.2** (*Weakly Nonlinear Vector Field*). -/
abbrev AssWeaklyNonlinear {m : ℕ} {τ : ℝ} (K A : ℝ) (F : ℝ × H[τ, m] → (Fin m → ℝ)) : Prop :=
  ODE.IsBoundedWeaklyNonlinearWith K A F

theorem assWeaklyNonlinear_iff {m : ℕ} {τ : ℝ} (K A : ℝ) (F : ℝ × H[τ, m] → (Fin m → ℝ)) :
    AssWeaklyNonlinear K A F ↔ ODE.IsBoundedWeaklyNonlinearWith K A F := Iff.rfl

/-- **Theorem 4.3** (*Global Existence for DDEs with Weakly Nonlinear Vector Field*). -/
theorem thm_global_existence {m : ℕ} {τ K A : ℝ} (hτ : 0 ≤ τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F) (t₀ : ℝ) :
    (∀ u : H[τ, m], ODE.IsGlobalNonautRetardedSol τ F t₀ u (ODE.nonautRetardedSol τ F t₀ u) ∧
      ∀ z : ℝ → (Fin m → ℝ), ODE.IsGlobalNonautRetardedSol τ F t₀ u z →
        EqOn z (ODE.nonautRetardedSol τ F t₀ u) (Ici (t₀ - τ))) ∧
    (∀ u : H[τ, m], ∀ t ≥ t₀,
      ‖ODE.nonautRetardedSol τ F t₀ u t‖ ≤
        ‖u‖ * Real.exp (K * (t - t₀)) + (A / K) * (Real.exp (K * (t - t₀)) - 1)) ∧
    (∀ u v : H[τ, m], ∀ t ≥ t₀,
      ‖ODE.nonautRetardedSol τ F t₀ u t - ODE.nonautRetardedSol τ F t₀ v t‖ ≤
        ‖u - v‖ * Real.exp (K * (t - t₀))) :=
  ⟨fun u ↦ ⟨ODE.isGlobalNonautRetardedSol_nonautRetardedSol hτ (hF.isWeaklyNonlinear_Ici t₀) u,
      fun _ hz ↦ ODE.eqOn_nonautRetardedSol_of_isGlobalNonautRetardedSol
        (hF.isWeaklyNonlinear_Ici t₀) hz⟩,
   fun u _ ht ↦ ODE.norm_nonautRetardedSol_le_driver hτ hF u ht,
   fun u v _ ht ↦ ODE.norm_nonautRetardedSol_sub_le hτ (hF.isWeaklyNonlinearWith_Ici t₀) u v ht⟩

/-- **Definition 4.4** (*Special Solution*). -/
abbrev IsSpecialSolution {m : ℕ} (τ : ℝ) (F : ℝ × H[τ, m] → (Fin m → ℝ))
    (y : ℝ → (Fin m → ℝ)) : Prop :=
  ODE.IsSpecialSol τ F y

/-- **Theorem 4.5** (*Existence and Uniqueness of Special Solutions*). -/
theorem thm_special_solutions_uniqueness {m : ℕ} {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₀ : Fin m → ℝ) :
    ∃! y : ℝ → (Fin m → ℝ), IsSpecialSolution τ F y ∧ y t₀ = y₀ :=
  ODE.existsUnique_isSpecialSol hτ hF hsmall t₀ y₀

/-- **Theorem 4.7** (*Exponential Attraction*). -/
theorem thm_special_solutions_exp_attraction {m : ℕ} {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) :
    (∀ u : H[τ, m],
      Tendsto (fun s : ℝ ↦ ODE.specialSol τ F s (ODE.nonautRetardedSol τ F t₀ u s) t₀)
        atTop (𝓝 (ODE.attractingInit τ F t₀ u)) ∧
      IsSpecialSolution τ F (ODE.attractingSpecialSol τ F t₀ u) ∧
      0 ≤ ODE.attractionConst τ F t₀ u ∧
      ∀ t ≥ t₀,
        Real.exp (t / τ) *
          ‖ODE.nonautRetardedSol τ F t₀ u t - ODE.attractingSpecialSol τ F t₀ u t‖ ≤
          ODE.attractionConst τ F t₀ u) ∧
    Continuous (ODE.attractionConst τ F t₀) :=
  ⟨fun u ↦ ⟨ODE.tendsto_specialSol_nonautRetardedSol hτ hF hsmall t₀ u,
      ODE.isSpecialSol_attractingSpecialSol hτ hF hsmall t₀ u,
      ODE.attractionConst_nonneg hτ hF hsmall t₀ u,
      fun _ ht ↦ ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF hsmall t₀ u ht⟩,
   ODE.continuous_attractionConst hτ hF hsmall t₀⟩

/-- **Corollary 4.8** (*Inertial Manifold*):
the manifold fiber $\mathcal{M}_t$ of special-solution slices is homeomorphic to $\mathbb{R}^m$,
forward invariant under the DDE flow, and exponentially attracts every trajectory slice. -/
theorem cor_inertial_manifold {m : ℕ} {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F)
    (hsmall : K * τ * Real.exp 1 < 1) :
    (∀ t : ℝ, Nonempty ((Fin m → ℝ) ≃ₜ ODE.inertialManifoldSlice τ F t)) ∧
    (∀ ⦃t₀ t : ℝ⦄, t₀ ≤ t → ∀ u ∈ ODE.inertialManifoldSlice τ F t₀,
      ODE.historySlice τ (ODE.nonautRetardedSol τ F t₀ u) t ∈ ODE.inertialManifoldSlice τ F t) ∧
    ∀ t₀ : ℝ, ∀ u : H[τ, m], ∀ ⦃t : ℝ⦄, t₀ + τ ≤ t →
      ODE.historySlice τ (ODE.attractingSpecialSol τ F t₀ u) t ∈ ODE.inertialManifoldSlice τ F t ∧
        ‖ODE.historySlice τ (ODE.nonautRetardedSol τ F t₀ u) t -
            ODE.historySlice τ (ODE.attractingSpecialSol τ F t₀ u) t‖ ≤
          Real.exp 1 * ODE.attractionConst τ F t₀ u * Real.exp (-t / τ) :=
  ⟨fun t ↦ ⟨ODE.inertialManifoldHomeomorph hτ hF hsmall t⟩,
   fun _ _ ht _ hu ↦
     ODE.historySlice_nonautRetardedSol_mem_inertialManifoldSlice hτ hF hsmall ht hu,
   fun t₀ u _ ht ↦ ODE.norm_historySlice_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF hsmall
     t₀ u ht⟩

/-- **Lemma 4.10** (*Exponential Growth Bound*). -/
theorem lem_special_solutions {m : ℕ} {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₀ z₀ : Fin m → ℝ) :
    let lam₁ := ODE.smallDelayCharRoot K τ
    (-1 / τ < lam₁ ∧ lam₁ < 0 ∧ lam₁ = -K * Real.exp (-lam₁ * τ) ∧
      K < |lam₁| ∧ |lam₁| < K * Real.exp 1) ∧
    (∀ ⦃t : ℝ⦄, t ≤ t₀ →
      ‖ODE.specialSol τ F t₀ y₀ t - ODE.specialSol τ F t₀ z₀ t‖ ≤
        ‖y₀ - z₀‖ * Real.exp (|lam₁| * (t₀ - t))) ∧
    (∀ ⦃t : ℝ⦄, t₀ ≤ t →
      ‖ODE.specialSol τ F t₀ y₀ t - ODE.specialSol τ F t₀ z₀ t‖ ≤
        ‖y₀ - z₀‖ * Real.exp (|lam₁| * τ + K * (t - t₀))) :=
  ⟨⟨ODE.neg_one_div_lt_smallDelayCharRoot hF.pos hτ hsmall,
    ODE.smallDelayCharRoot_neg hF.pos hτ hsmall,
    ODE.smallDelayCharRoot_eq_neg_mul_exp hF.pos hτ hsmall,
    ODE.lt_abs_smallDelayCharRoot hF.pos hτ hsmall,
    ODE.abs_smallDelayCharRoot_lt hF.pos hτ hsmall⟩,
   fun _ ht ↦ ODE.norm_specialSol_sub_le_of_le hτ hF hsmall ht y₀ z₀,
   fun _ ht ↦ ODE.norm_specialSol_sub_le_of_ge hτ hF hsmall ht y₀ z₀⟩

/-- **Theorem 4.11** (*ODE for Special Solutions*). -/
theorem thm_special_solutions_ode {m : ℕ} {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, m] → (Fin m → ℝ)} (hF : AssWeaklyNonlinear K A F)
    (hsmall : K * τ * Real.exp 1 < 1) :
    let Ftilde := ODE.specialODEField τ F
    let lam₁ := ODE.smallDelayCharRoot K τ
    Continuous (uncurry Ftilde) ∧
    (∀ t : ℝ, ∀ x y : Fin m → ℝ, ‖Ftilde t x - Ftilde t y‖ ≤ |lam₁| * ‖x - y‖) ∧
    (∀ t₀ : ℝ, ∀ y₀ : Fin m → ℝ,
      ODE.specialSol τ F t₀ y₀ t₀ = y₀ ∧
      (∀ t : ℝ, HasDerivAt (ODE.specialSol τ F t₀ y₀)
        (Ftilde t (ODE.specialSol τ F t₀ y₀ t)) t) ∧
      ∀ z : ℝ → (Fin m → ℝ), z t₀ = y₀ → (∀ t : ℝ, HasDerivAt z (Ftilde t (z t)) t) →
        z = ODE.specialSol τ F t₀ y₀) := by
  intro Ftilde lam₁
  refine ⟨ODE.continuous_uncurry_specialODEField hτ hF hsmall,
    fun t x y ↦ ODE.norm_specialODEField_sub_le hτ hF hsmall t x y, fun t₀ y₀ ↦ ?_⟩
  refine ⟨ODE.specialSol_init τ F t₀ y₀,
    fun t ↦ ODE.hasDerivAt_specialSol_specialODEField hτ hF hsmall t₀ y₀ t, fun z hz0 hzd ↦ ?_⟩
  funext t
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (ODE.continuous_uncurry_specialODEField hτ hF hsmall)
    (ODE.norm_specialODEField_sub_le hτ hF hsmall) hz0 hzd t).trans
    (ODE.specialSol_eq_nonautFlowGlobal hτ hF hsmall t₀ y₀ t).symm

/-- **Definition 4.13** (*Weakly Nonlinear Neural DDE*):
subset $\overline{\textup{NDDE}}^k_\tau(\mathcal{X}, \mathbb{R}^q)$ of neural DDEs whose vector
field is globally defined on $\mathbb{R} \times \mathcal{C}$ and satisfies Assumption 4.2. -/
@[expose] def NDDEWeaklyNonlinearClass (k : ℕ∞) (n q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ m : ℕ, 0 < m ∧ ∃ D : NDDEData n m q τ T X,
    D.Ω_t = univ ∧ D.Ω_y = univ ∧ D.IsValid k ∧
    (∃ K A : ℝ, AssWeaklyNonlinear K A D.F) ∧ EqOn Φ D.eval X}

/-- **Theorem 4.14** (*Equivalent Weakly Nonlinear Neural DDE*):
for any neural DDE `D` on $\Omega_t \times \mathcal{C}$ with $k \ge 1$ and global Lipschitz
constant $K > 0$ in its second variable on $\Omega_t \times \mathcal{C}$, time-clamping produces
$\overline{F} \in C^{0,k}_b(\mathbb{R} \times \mathcal{C}, \mathbb{R}^m)$ agreeing with $F$ on
$[0, T] \times \mathcal{C}$, satisfying Assumption 4.2 with the same Lipschitz constant $K$, and
defining $\overline{\Phi} \in \overline{\textup{NDDE}}^k_\tau(\mathcal{X}, \mathbb{R}^q)$ with
$\overline{\Phi} = \Phi$ on $\mathcal{X}$. -/
theorem thm_ndde_extended {n m q : ℕ} {τ T K : ℝ} {k : ℕ∞} {X : Set (Fin n → ℝ)}
    (hm : 0 < m) (hX : IsOpen X) (hk : (1 : ℕ∞) ≤ k) (hK : 0 < K)
    (D : NDDEData n m q τ T X) (hD_Ωy : D.Ω_y = univ) (hD : D.IsValid k)
    (hlip : D.IsLipschitzSndOn univ K) :
    let Fbar := ODE.timeClampField 0 T D.F
    ∃ Dbar : NDDEData n m q τ T X,
      Dbar.F = Fbar ∧ Dbar.Ω_t = univ ∧ Dbar.Ω_y = univ ∧
      Dbar.W = D.W ∧ Dbar.Wtilde = D.Wtilde ∧ Dbar.b = D.b ∧ Dbar.btilde = D.btilde ∧
      (∀ t ∈ Icc 0 T, ∀ u : H[τ, m], Fbar (t, u) = D.F (t, u)) ∧
      ODE.IsContDiffBoundedSnd k univ Fbar ∧
      (∃ A ≥ 0, AssWeaklyNonlinear K A Fbar) ∧
      Dbar.IsValid k ∧
      EqOn Dbar.eval D.eval X ∧
      Dbar.eval ∈ NDDEWeaklyNonlinearClass k n q τ T X := by
  intro Fbar
  rcases hD with ⟨hτ, hτT, hass, _, _, hF_cd_imp⟩
  have hT : 0 ≤ T := hτ.trans hτT
  rcases hass with ⟨hΩt, _, hIcc_t, _, hsol_D⟩
  have hF_cd := hF_cd_imp hk
  rw [hD_Ωy] at hF_cd
  have hF_icc : ODE.IsContDiffBoundedSnd k (Icc 0 T ×ˢ univ) D.F :=
    hF_cd.mono_of_isOpen_snd (prod_mono_left hIcc_t)
      (fun p hp ↦ by simp [hp.1])
      (fun p hp ↦ by simp [hp.1])
  have hFbar_cd : ODE.IsContDiffBoundedSnd k univ Fbar := by
    rw [← univ_prod_univ]
    exact ODE.isContDiffBoundedSnd_timeClampField hT isOpen_univ hF_icc
  have hFbar_cont : Continuous Fbar := (ODE.isContDiffBoundedSnd_univ_iff.mp hFbar_cd).1
  have hFbar_eq : ∀ t ∈ Icc 0 T, ∀ u : H[τ, m], Fbar (t, u) = D.F (t, u) :=
    fun t ht u ↦ ODE.timeClampField_eq_of_mem_Icc ht D.F u
  have hFbar_lip : ∀ t : ℝ, ∀ u v : H[τ, m], ‖Fbar (t, u) - Fbar (t, v)‖ ≤ K * ‖u - v‖ := by
    intro t u v
    exact hlip (ODE.timeClamp 0 T t) (hIcc_t (ODE.timeClamp_mem_Icc hT t)) u trivial v trivial
  have h0_cont : Continuous (fun t : ℝ ↦ ‖Fbar (t, 0)‖) :=
    continuous_norm.comp (hFbar_cont.comp (continuous_id.prodMk continuous_const))
  obtain ⟨t_m, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ h0_cont.continuousOn
  let A := ‖Fbar (t_m, 0)‖
  have hFbar_wn : AssWeaklyNonlinear K A Fbar := by
    rw [AssWeaklyNonlinear, ODE.isBoundedWeaklyNonlinearWith_iff]
    refine ⟨hK, norm_nonneg _, hFbar_cont, fun t ↦ ?_, hFbar_lip⟩
    have hcl : Fbar (t, 0) = Fbar (ODE.timeClamp 0 T t, 0) := by
      dsimp only [Fbar]; rw [ODE.timeClampField_apply,
        ODE.timeClampField_eq_of_mem_Icc (ODE.timeClamp_mem_Icc hT t) D.F 0]
    rw [hcl]
    exact ht_max (ODE.timeClamp_mem_Icc hT t)
  let Dbar : NDDEData n m q τ T X := {
    Ω_t := univ
    Ω_y := univ
    F := Fbar
    W := D.W
    Wtilde := D.Wtilde
    b := D.b
    btilde := D.btilde
    sol := fun y₀ ↦ ODE.nonautRetardedSol τ Fbar 0 (ODE.constHistory τ y₀)
  }
  have hDbar_ass : Dbar.AssVectorField :=
    ⟨isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun y₀ _ ↦
      ⟨ODE.isNonautRetardedSolOn_nonautRetardedSol hτ hT (hFbar_wn.isWeaklyNonlinear_Ici 0) _,
       fun _ _ ↦ trivial⟩⟩
  have hDbar_cd_prod : ODE.IsContDiffBoundedSnd k (Dbar.Ω_t ×ˢ Dbar.Ω_y) Dbar.F := by
    simpa [Dbar, univ_prod_univ] using hFbar_cd
  obtain ⟨hDbar_uniq, hDbar_smooth⟩ :=
    lem_ndde_regularity Dbar hτ hT hX hk hDbar_ass hDbar_cd_prod
  have hDbar_valid : Dbar.IsValid k :=
    ⟨hτ, hτT, hDbar_ass, hDbar_uniq, hDbar_smooth.continuousOn, fun _ ↦ hDbar_cd_prod⟩
  have heval_eq : EqOn Dbar.eval D.eval X := by
    intro x hx
    let y₀ := D.inputLayer x
    obtain ⟨hy_sol, _⟩ := hsol_D y₀ ⟨x, hx, rfl⟩
    have hy_bar : ODE.IsNonautRetardedSolOn τ Fbar 0 T (ODE.constHistory τ y₀) (D.sol y₀) :=
      (ODE.isNonautRetardedSolOn_timeClampField_iff le_rfl le_rfl).mpr hy_sol
    have hT_mem : T ∈ Icc (-τ) T := ⟨by linarith, le_rfl⟩
    have hsol_eq := hDbar_uniq y₀ ⟨x, hx, rfl⟩ (D.sol y₀) hy_bar (fun _ _ ↦ trivial) hT_mem
    dsimp only [NDDEData.eval, NDDEData.outputLayer, NDDEData.inputLayer, Dbar, y₀] at hsol_eq ⊢
    rw [← hsol_eq]
  exact ⟨Dbar, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hFbar_eq, hFbar_cd,
    ⟨A, norm_nonneg _, hFbar_wn⟩, hDbar_valid, heval_eq,
    ⟨m, hm, Dbar, rfl, rfl, hDbar_valid, ⟨K, A, hFbar_wn⟩, fun _ _ ↦ rfl⟩⟩

end SmallDelayTheory

/-! ### 4. Running Scalar Linear Pure-Delay Examples (`ex:linear1`, `ex:linear2`, `ex:linear3`) -/

section LinearPureDelayExamples

/-- Method-of-steps polynomial $P_N(t) = y_0 \left(1 + \sum_{k=1}^N K_0^k
\frac{(t - t_0 - (k-1)\tau)^k}{k!}\right)$ on $[t_0 + (N-1)\tau, t_0 + N\tau]$
(`\label{ex:linear1}`, `paper.tex:1304`). -/
noncomputable def linearStepPoly (K₀ τ t₀ y₀ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  y₀ * (1 + ∑ j ∈ Finset.range N,
    K₀ ^ (j + 1) * (t - t₀ - (j : ℝ) * τ) ^ (j + 1) / ((j + 1).factorial : ℝ))

theorem linearStepPoly_zero (K₀ τ t₀ y₀ t : ℝ) : linearStepPoly K₀ τ t₀ y₀ 0 t = y₀ := by
  simp [linearStepPoly]

theorem linearStepPoly_succ_at_knot (K₀ τ t₀ y₀ : ℝ) (N : ℕ) :
    linearStepPoly K₀ τ t₀ y₀ (N + 1) (t₀ + (N : ℝ) * τ) =
      linearStepPoly K₀ τ t₀ y₀ N (t₀ + (N : ℝ) * τ) := by
  simp [linearStepPoly, Finset.sum_range_succ, sub_self, zero_pow (Nat.succ_ne_zero N)]

theorem hasDerivAt_linearStepPoly_succ (K₀ τ t₀ y₀ : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (linearStepPoly K₀ τ t₀ y₀ (N + 1))
      (K₀ * linearStepPoly K₀ τ t₀ y₀ N (t - τ)) t := by
  have hterm : ∀ j ∈ Finset.range (N + 1),
      HasDerivAt (fun s : ℝ ↦
        K₀ ^ (j + 1) * (s - t₀ - (j : ℝ) * τ) ^ (j + 1) / ((j + 1).factorial : ℝ))
        (K₀ ^ (j + 1) * (t - t₀ - (j : ℝ) * τ) ^ j / (j.factorial : ℝ)) t := by
    intro j _
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀ - (j : ℝ) * τ) 1 t := by
      simpa using ((hasDerivAt_id' t).sub_const t₀).sub_const ((j : ℝ) * τ)
    have hpow := ((hsub.pow (j + 1)).const_mul (K₀ ^ (j + 1))).div_const ((j + 1).factorial : ℝ)
    have hpow' : HasDerivAt (fun s : ℝ ↦
        K₀ ^ (j + 1) * (s - t₀ - (j : ℝ) * τ) ^ (j + 1) / ((j + 1).factorial : ℝ)) _ t :=
      hpow.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hpow'.congr_deriv ?_
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hj_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.add_sub_cancel, mul_one, hfac]; push_cast
    field_simp [hj_ne, hfac_ne]
  have hsum := HasDerivAt.sum hterm
  have h1 := ((hasDerivAt_const t (1 : ℝ)).add hsum).const_mul y₀
  have h1' : HasDerivAt (linearStepPoly K₀ τ t₀ y₀ (N + 1)) _ t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [linearStepPoly])
  refine h1'.congr_deriv ?_
  rw [zero_add, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hshift : ∀ i ∈ Finset.range N,
      K₀ ^ (i + 1 + 1) * (t - t₀ - ((i + 1 : ℕ) : ℝ) * τ) ^ (i + 1) /
          ((i + 1).factorial : ℝ) =
        K₀ * (K₀ ^ (i + 1) * (t - τ - t₀ - (i : ℝ) * τ) ^ (i + 1) /
          ((i + 1).factorial : ℝ)) := fun i _ ↦ by
    push_cast; rw [pow_succ']; ring
  rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, linearStepPoly]
  ring

/-- **Example 4.6(a)** (`\label{ex:linear1}`, non-uniqueness for $K_0 \tau = -\pi / 2$):
$K \tau e = \pi e / 2 > 1$ and infinitely many harmonic special solutions pass through $(t_0, y_0)$.
-/
theorem ex_linear1_nonunique {τ : ℝ} (hτ : 0 < τ) (t₀ y₀ c : ℝ) :
    1 < |-Real.pi / (2 * τ)| * τ * Real.exp 1 ∧
      ODE.IsSpecialSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le (-Real.pi / (2 * τ)))
        (fun t ↦ y₀ * Real.cos ((-Real.pi / (2 * τ)) * (t - t₀)) +
          c * Real.sin ((-Real.pi / (2 * τ)) * (t - t₀))) := by
  refine ⟨ODE.one_lt_abs_mul_delay_mul_exp_neg_pi_div_two hτ, ?_⟩
  have hsp := ODE.isSpecialSol_harmonicPureDelay (E := ℝ) hτ t₀ y₀ (-c) (1 : ℝ)
  have hfun : (fun t ↦ (y₀ * Real.cos (Real.pi / (2 * τ) * (t - t₀)) +
      -c * Real.sin (Real.pi / (2 * τ) * (t - t₀))) • (1 : ℝ)) =
      (fun t ↦ y₀ * Real.cos ((-Real.pi / (2 * τ)) * (t - t₀)) +
        c * Real.sin ((-Real.pi / (2 * τ)) * (t - t₀))) := by
    ext t
    rw [show (-Real.pi / (2 * τ)) * (t - t₀) = -(Real.pi / (2 * τ) * (t - t₀)) by ring,
      Real.cos_neg, Real.sin_neg]
    simp [smul_eq_mul]
  rwa [hfun] at hsp

/-- **Example 4.6(b)** (`\label{ex:linear1}`, Lambert $W_0$ and $W_{-1}$ branches under
$|K_0| \tau e < 1$): $y_{\lambda_1}$ is the unique special solution through $(t_0, y_0)$, while for
$-1 < K_0 \tau e < 0$, $y_{\lambda_2}$ solves the DDE on all of $\mathbb{R}$ with
$y_{\lambda_2}(t_0) = y_0$ but fails the special-solution growth condition when $y_0 \ne 0$. -/
theorem ex_linear1_lambertW {τ K₀ : ℝ} (hτ : 0 < τ) (hsmall : |K₀| * τ * Real.exp 1 < 1)
    (t₀ y₀ : ℝ) :
    (∀ t : ℝ, ODE.specialSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀) t₀ y₀ t =
      Real.exp ((Real.lambertW (K₀ * τ) / τ) * (t - t₀)) * y₀) ∧
    (K₀ * τ < 0 → y₀ ≠ 0 →
      ODE.IsAllTimeNonautRetardedSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀)
        (fun t ↦ Real.exp ((Real.lambertWNeg (K₀ * τ) / τ) * (t - t₀)) * y₀) ∧
      ¬ ODE.IsSpecialSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀)
        (fun t ↦ Real.exp ((Real.lambertWNeg (K₀ * τ) / τ) * (t - t₀)) * y₀)) := by
  refine ⟨fun t ↦ ?_, fun hneg hy₀ ↦ ?_⟩
  · simpa [smul_eq_mul] using ODE.specialSol_linearPureDelay (E := ℝ) hτ hsmall t₀ y₀ t
  · have hK₀ : K₀ < 0 := neg_of_mul_neg_left hneg hτ.le
    exact ⟨by simpa [smul_eq_mul] using
        ODE.isAllTimeNonautRetardedSol_lambertWNeg_linearPureDelay (E := ℝ) hτ hK₀ hsmall t₀ y₀,
      by simpa [smul_eq_mul] using
        ODE.not_isSpecialSol_lambertWNeg_linearPureDelay (E := ℝ) hτ hK₀ hsmall t₀ hy₀⟩

/-- **Example 4.6(c)** (`\label{ex:linear1}`, exact polynomial method-of-steps formula):
for any $K_0 \in \mathbb{R}$, $\tau > 0$, $t_0, y_0 \in \mathbb{R}$, and $N \in \mathbb{N}$,
the global solution $y(t_0, c_{y_0})$ of $y'(t) = K_0 y(t - \tau)$ equals `linearStepPoly` on
$[t_0 + (N - 1)\tau, t_0 + N\tau]$. -/
theorem ex_linear1_method_of_steps {τ K₀ : ℝ} (hτ : 0 < τ) (t₀ y₀ : ℝ) (N : ℕ) :
    EqOn (ODE.nonautRetardedSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀) t₀
      (ODE.constHistory τ y₀))
      (linearStepPoly K₀ τ t₀ y₀ N) (Icc (t₀ + ((N : ℝ) - 1) * τ) (t₀ + (N : ℝ) * τ)) := by
  let F := ODE.linearPureDelayField (E := ℝ) hτ.le K₀
  let y := ODE.nonautRetardedSol τ F t₀ (ODE.constHistory τ y₀)
  have hF_wn : ODE.IsBoundedWeaklyNonlinearWith (|K₀| + 1) 0 F :=
    ODE.isBoundedWeaklyNonlinearWith_linearPureDelay hτ.le (by positivity) (by linarith)
  have hy_cont : Continuous y :=
    ODE.continuous_nonautRetardedSol hτ.le (hF_wn.isWeaklyNonlinear_Ici t₀) _
  have hy_glob := ODE.isGlobalNonautRetardedSol_nonautRetardedSol hτ.le
    (hF_wn.isWeaklyNonlinear_Ici t₀) (ODE.constHistory τ y₀)
  induction N with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_sub, neg_one_mul, zero_mul, add_zero] at ht
    let s : Icc (-τ) 0 := ⟨t - t₀, by linarith [ht.1], by linarith [ht.2]⟩
    have hinit : y (t₀ + s.1) = y₀ := by
      simpa [y, F] using ODE.nonautRetardedSol_init_apply (t₀ := t₀) hτ.le F
        (ODE.constHistory τ y₀) s
    change y t = _
    rw [show t = t₀ + s.1 by dsimp [s]; ring, hinit, linearStepPoly_zero]
  | succ N ih =>
    let a := t₀ + (N : ℝ) * τ
    let b := t₀ + ((N + 1 : ℕ) : ℝ) * τ
    have ht₀a : t₀ ≤ a := by dsimp [a]; nlinarith
    have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
    have ht₀b : t₀ ≤ b := ht₀a.trans hab
    have ha_prev : a ∈ Icc (t₀ + ((N : ℝ) - 1) * τ) (t₀ + (N : ℝ) * τ) :=
      ⟨by dsimp [a]; linarith, le_rfl⟩
    have hya : y a = linearStepPoly K₀ τ t₀ y₀ (N + 1) a := by
      dsimp only [y, F]; rw [ih ha_prev, linearStepPoly_succ_at_knot]
    have hFc : Continuous fun s ↦ F (s, ODE.historySlice τ y s) :=
      hF_wn.continuous.comp (continuous_id.prodMk (ODE.continuous_historySlice hy_cont))
    have hy_on := hy_glob.isNonautRetardedSolOn ht₀b
    have hy_int := ((ODE.isNonautRetardedSolOn_iff_integral hτ.le ht₀b hy_cont.continuousOn
      hFc.continuousOn).mp hy_on).2
    intro t ht
    have htb : t ∈ Icc a b := by
      dsimp [a, b]; push_cast at ht ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hy_diff : y t - y a = ∫ s in a..t, F (s, ODE.historySlice τ y s) := by
      rw [hy_int t ⟨ht₀a.trans htb.1, htb.2⟩, hy_int a ⟨ht₀a, hab⟩, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable t₀ a)
          (hFc.intervalIntegrable a t)]
      abel
    have hcongr : ∫ s in a..t, F (s, ODE.historySlice τ y s) =
        ∫ s in a..t, K₀ * linearStepPoly K₀ τ t₀ y₀ N (s - τ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsa : s ∈ Icc a t := uIcc_of_le htb.1 ▸ hs
      have hshift : s + -τ ∈ Icc (t₀ + ((N : ℝ) - 1) * τ) (t₀ + (N : ℝ) * τ) := by
        dsimp [a, b] at hsa htb; push_cast at htb
        exact ⟨by linarith [hsa.1], by linarith [hsa.2, htb.2]⟩
      dsimp only [F]; rw [ODE.linearPureDelayField_def]; dsimp only
      rw [ODE.historySlice_apply_of_continuous hy_cont]
      simp only [smul_eq_mul]
      dsimp only [y, F]; rw [ih hshift, show s + -τ = s - τ by ring]
    have hp_cont : Continuous fun s ↦ K₀ * linearStepPoly K₀ τ t₀ y₀ N (s - τ) := by
      unfold linearStepPoly; fun_prop
    have hp_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_linearStepPoly_succ K₀ τ t₀ y₀ N s) (hp_cont.intervalIntegrable a t)
    rw [hcongr, hp_int, hya] at hy_diff
    change y t = _; linarith

/-- Specialization of `ex_linear1_method_of_steps` to $t_0 = 0$ (`paper.tex:1304`). -/
theorem ex_linear1_method_of_steps_zero {τ K₀ : ℝ} (hτ : 0 < τ) (y₀ : ℝ) (N : ℕ) :
    EqOn (ODE.nonautRetardedSol τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀) 0
      (ODE.constHistory τ y₀))
      (linearStepPoly K₀ τ 0 y₀ N) (Icc (((N : ℝ) - 1) * τ) ((N : ℝ) * τ)) := by
  simpa using ex_linear1_method_of_steps hτ 0 y₀ N

/-- **Example 4.9** (`\label{ex:linear2}`, explicit inertial manifold and exponential tube for the
scalar linear pure-delay DDE under $|K_0| \tau e < 1$). -/
theorem ex_linear2_inertial_and_tube {τ K₀ : ℝ} (hτ : 0 < τ) (hsmall : |K₀| * τ * Real.exp 1 < 1)
    (t₀ t y₀ : ℝ) :
    let F := ODE.linearPureDelayField (E := ℝ) hτ.le K₀
    let lam₁ := Real.lambertW (K₀ * τ) / τ
    (ODE.inertialManifoldSlice τ F t =
      {u : C(Icc (-τ) 0, ℝ) | ∃ c : ℝ, ∀ s : Icc (-τ) 0,
        u s = c * Real.exp (lam₁ * (t + s.1 - t₀))}) ∧
    (Tendsto (fun s : ℝ ↦
        ODE.nonautRetardedSol τ F t₀ (ODE.constHistory τ y₀) s * Real.exp (lam₁ * (t₀ - s)))
      atTop (𝓝 (ODE.attractingInit τ F t₀ (ODE.constHistory τ y₀))) ∧
      ∀ s ≥ t₀,
        |ODE.nonautRetardedSol τ F t₀ (ODE.constHistory τ y₀) s -
          ODE.attractingSpecialSol τ F t₀ (ODE.constHistory τ y₀) s| ≤
          ODE.attractionConst τ F t₀ (ODE.constHistory τ y₀) * Real.exp (-s / τ)) := by
  intro F lam₁
  let K : ℝ := max |K₀| (1 / (2 * τ * Real.exp 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK_small : K * τ * Real.exp 1 < 1 := by
    rcases max_choice |K₀| (1 / (2 * τ * Real.exp 1)) with hmax | hmax
    · dsimp only [K]; rw [hmax]; exact hsmall
    · dsimp only [K]; rw [hmax]
      have : 1 / (2 * τ * Real.exp 1) * τ * Real.exp 1 = (1 : ℝ) / 2 := by
        field_simp [hτ.ne', (Real.exp_pos 1).ne']
      linarith
  have hF_wn : ODE.IsBoundedWeaklyNonlinearWith K 0 F :=
    ODE.isBoundedWeaklyNonlinearWith_linearPureDelay hτ.le hK_pos (le_max_left _ _)
  have hsp_eq : ∀ a z r : ℝ, ODE.specialSol τ F a z r = Real.exp (lam₁ * (r - a)) * z := fun a z r ↦
    by simpa [F, lam₁, smul_eq_mul] using ODE.specialSol_linearPureDelay (E := ℝ) hτ hsmall a z r
  refine ⟨?_, ?_, ?_⟩
  · ext u; rw [ODE.mem_inertialManifoldSlice]
    change (∃ z : ℝ, ODE.historySlice τ (ODE.specialSol τ F t z) t = u) ↔
      ∃ c : ℝ, ∀ s : Icc (-τ) 0, u s = c * Real.exp (lam₁ * (t + s.1 - t₀))
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      refine ⟨z * Real.exp (lam₁ * (t₀ - t)), fun s ↦ ?_⟩
      have hc_sp : Continuous (ODE.specialSol τ F t z) := by
        have : ODE.specialSol τ F t z = fun r ↦ Real.exp (lam₁ * (r - t)) * z :=
          funext (hsp_eq t z)
        rw [this]; fun_prop
      rw [ODE.historySlice_apply_of_continuous hc_sp, hsp_eq t z (t + s.1), mul_comm _ z,
        mul_assoc, ← Real.exp_add]
      congr 2; ring
    · rintro ⟨c, hu⟩
      refine ⟨c * Real.exp (lam₁ * (t - t₀)), ?_⟩
      ext s
      have hc_sp : Continuous (ODE.specialSol τ F t (c * Real.exp (lam₁ * (t - t₀)))) := by
        have : ODE.specialSol τ F t (c * Real.exp (lam₁ * (t - t₀))) =
            fun r ↦ Real.exp (lam₁ * (r - t)) * (c * Real.exp (lam₁ * (t - t₀))) :=
          funext (hsp_eq t _)
        rw [this]; fun_prop
      rw [ODE.historySlice_apply_of_continuous hc_sp, hsp_eq, hu s]
      calc Real.exp (lam₁ * (t + s.1 - t)) * (c * Real.exp (lam₁ * (t - t₀)))
          = c * (Real.exp (lam₁ * (t + s.1 - t)) * Real.exp (lam₁ * (t - t₀))) := by ring
        _ = c * Real.exp (lam₁ * (t + s.1 - t₀)) := by rw [← Real.exp_add]; congr 2; ring
  · have htend := ODE.tendsto_specialSol_nonautRetardedSol hτ hF_wn hK_small t₀
      (ODE.constHistory τ y₀)
    refine htend.congr fun s ↦ ?_
    rw [hsp_eq s _ t₀, mul_comm]
  · intro s hs
    have hbd := ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF_wn hK_small t₀
      (ODE.constHistory τ y₀) hs
    have hm := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-s / τ)).le
    rw [Real.norm_eq_abs, mul_comm (Real.exp (s / τ)), mul_assoc, ← Real.exp_add,
      show s / τ + -s / τ = 0 by ring, Real.exp_zero, mul_one] at hm
    exact hm

/-- **Example 4.12** (`\label{ex:linear3}`, explicit generating ODE
$\widetilde{F}(t, y) = \lambda_1 y$ for the scalar linear pure-delay DDE under $|K_0| \tau e < 1$).
-/
theorem ex_linear3_generating_ode {τ K₀ : ℝ} (hτ : 0 < τ) (hsmall : |K₀| * τ * Real.exp 1 < 1)
    (t y : ℝ) :
    ODE.specialODEField τ (ODE.linearPureDelayField (E := ℝ) hτ.le K₀) t y =
      (Real.lambertW (K₀ * τ) / τ) * y := by
  let F := ODE.linearPureDelayField (E := ℝ) hτ.le K₀
  let lam₁ := Real.lambertW (K₀ * τ) / τ
  have hgt : -Real.exp (-1) ≤ K₀ * τ := by
    have h0 : -(K₀ * τ) ≤ |K₀| * τ := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs K₀) hτ.le
    have h1 : -(K₀ * τ) * Real.exp 1 < 1 :=
      (mul_le_mul_of_nonneg_right h0 (Real.exp_pos 1).le).trans_lt hsmall
    have h2 : -(K₀ * τ) < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; exact h1
    linarith
  have hsp_eq : ODE.specialSol τ F t y = fun r ↦ Real.exp (lam₁ * (r - t)) * y :=
    funext fun r ↦ by
      simpa [F, lam₁, smul_eq_mul] using ODE.specialSol_linearPureDelay (E := ℝ) hτ hsmall t y r
  have hc_sp : Continuous (ODE.specialSol τ F t y) := by rw [hsp_eq]; fun_prop
  rw [ODE.specialODEField_def]; nth_rw 1 [ODE.linearPureDelayField_def]; dsimp only
  change K₀ • (ODE.historySlice τ (ODE.specialSol τ F t y) t) ⟨-τ, _⟩ = _
  rw [ODE.historySlice_apply_of_continuous hc_sp, hsp_eq]
  simp only [smul_eq_mul]
  have hw := Real.lambertW_mul_exp hgt
  have hchar : K₀ * Real.exp (lam₁ * (t + -τ - t)) = lam₁ := by
    have h1 : lam₁ * (t + -τ - t) = -Real.lambertW (K₀ * τ) := by
      dsimp [lam₁]; field_simp [hτ.ne']; ring
    rw [h1, Real.exp_neg]; dsimp [lam₁]
    field_simp [hτ.ne', (Real.exp_pos (Real.lambertW (K₀ * τ))).ne']
    linarith [hw]
  calc K₀ * (Real.exp (lam₁ * (t + -τ - t)) * y)
      = (K₀ * Real.exp (lam₁ * (t + -τ - t))) * y := by ring
    _ = lam₁ * y := by rw [hchar]

end LinearPureDelayExamples

end Papers.arxiv_2505_07244

